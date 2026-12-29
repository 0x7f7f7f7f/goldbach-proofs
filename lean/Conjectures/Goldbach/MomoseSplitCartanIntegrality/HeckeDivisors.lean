import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalDivisors
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOrders
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeNorms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateExpansion
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskHecke
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeDivisors in the Goldbach archive (Apache-2.0).

section DiskNormCoeff

/-! Transfer of multiplicity from a localized zero divisor to the prime norm. -/

open Curve ColemanLog CuspField.ClassicalJ
open scoped Classical
noncomputable section
namespace CuspZeros

variable {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime] (q : Nat.Primes)

theorem hecke_lower {d d' : ColemanLog.Divisor ℓ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (z : Disk ℓ) (hz : z.val ≠ 0)
    (h : orderAt d (z.val ^ q.val) + (if q.val = p then 0 else
      ∑ w ∈ Polynomial.nthRootsFinset q.val z.val, orderAt d w) ≤ orderAt d' z.val) :
    heckeDivisor p (q.val-1) d z ≤ d' z := by
  have hi := Int.ofNat_le.mpr h
  rw [Nat.cast_add,orderAt_cast hd' z] at hi
  have hpow := orderAt_cast hd (powerPoint z q.property.pos)
  change (orderAt d (z.val ^ q.val) : ℤ) = _ at hpow
  rw [hpow] at hi
  rw [DiskHecke.hecke_coeff hp.out q d z hz]
  by_cases he : q.val = p
  · rw [if_pos he,Nat.cast_zero] at hi
    rw [if_pos he]
    exact hi
  rw [if_neg he,Nat.cast_sum] at hi
  rw [if_neg he]
  apply le_trans _ hi
  apply le_of_eq
  rw [←Finset.sum_coe_sort (Polynomial.nthRootsFinset q.val z.val)
    (fun w => (orderAt d w : ℤ))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun w _ =>
    (orderAt_cast hd (DiskHecke.rootPoint z q.property.pos w)).symm)

theorem degree_norm (p : ℕ) (q : Nat.Primes) :
    (HeckeNorm.degree p q : ℤ) = DiskHecke.multiplier p q := by
  unfold HeckeNorm.degree DiskHecke.multiplier
  split <;> simp_all

abbrev localFibres (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :=
  fibres (model p) (relation p) ℓ

abbrev sectionZeros (f : K p) (n : ℤ) :=
  div ℚ f + Finsupp.single (model p).o n

set_option maxHeartbeats 200000 in
theorem first_orders (ℓ : ℕ) [Fact ℓ.Prime] {f : K p} (hf : f ≠ 0)
    (ha : f ∈ (model p).o.affineRing) (n : ℤ) :
    ∀ z : ℂ_[ℓ], z ≠ 0 → ‖z‖ < 1 →
      DiskOrder.PointOrder z (HeckeNorm.first ℓ f)
        (orderAt ((localFibres p ℓ).localize 1 (sectionZeros f n)) z) := by
  have h₀ : (⟨f,ha⟩ : (model p).o.affineRing) ≠ 0 := fun h => hf (congrArg Subtype.val h)
  have h := all_orders (ℓ := ℓ) (model p) (relation p) n h₀
  rw [HeckeNorm.first_apply]
  unfold CuspEval.extend at h
  unfold localFibres sectionZeros
  exact h

set_option maxHeartbeats 200000 in
theorem norm_regular (ℓ : ℕ) [Fact ℓ.Prime] {f : K p} (hf : f ≠ 0) (ha : f ∈ (model p).o.affineRing)
    (n m : ℤ) (hd : 0 ≤ sectionZeros f n)
    (hd' : 0 ≤ sectionZeros (HeckeNorm.norm q f) m)
    (z : Disk ℓ) (hz : z.val ≠ 0) :
    heckeDivisor p (q.val-1) ((localFibres p ℓ).localize 1 (sectionZeros f n)) z ≤
      (localFibres p ℓ).localize 1 (sectionZeros (HeckeNorm.norm q f) m) z := by
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  let S := localFibres p ℓ
  let d := S.localize 1 (sectionZeros f n)
  let d' := S.localize 1 (sectionZeros (HeckeNorm.norm q f) m)
  refine hecke_lower (p := p) (d := d) (d' := d') q (S.localize_pos hd 1)
    (S.localize_pos hd' 1) z hz ?_
  have hb : CuspEval.CoeffBounded (HeckeNorm.second ℓ f) := by
    rw [HeckeNorm.second_apply]
    exact CuspEval.bounded_extend ℓ ((model p).both_bounded_affine (relation p) ha).2
  refine DiskOrder.hecke (ℓ := ℓ) (f₁ := HeckeNorm.first ℓ f) (f₂ := HeckeNorm.second ℓ f)
    (N₁ := HeckeNorm.first ℓ (HeckeNorm.norm q f)) (a := orderAt d) (z := z.val)
    (n := orderAt d' z.val) p q.val (fun h => HeckeNorm.good_expansion ℓ q h f)
    (fun h => HeckeNorm.bad_expansion ℓ q h f) hb ?_ ?_ hz z.property
  · exact first_orders ℓ hf ha n
  · exact first_orders ℓ (HeckeNorm.norm_ne_zero q hf) (HeckeNorm.preserve_affine q ha)
      m z.val hz z.property

end CuspZeros

end
end DiskNormCoeff

section DiskNorm

/-! A whole rational section under repeated prime norms.
Only a lower bound is used away from the distinguished cusp. -/

open Curve ColemanLog CuspField.ClassicalJ CuspOperators
open scoped Classical
noncomputable section
namespace CuspZeros

variable {p : ℕ} [hp : Fact p.Prime] {E : Curve.Divisor ℚ (K p)}

theorem norm_one (hE : 0 ≤ E) (ho : E (model p).o' = 0)
    (he : isPrincipal (centered (model p).o E)) (q : Nat.Primes) :
    ∃ A : Curve.Divisor ℚ (K p), 0 ≤ A ∧ A (model p).o' = 0 ∧
      A.deg = DiskHecke.multiplier p q * E.deg ∧ isPrincipal (centered (model p).o A) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        heckeDivisor p (q.val-1) ((localFibres p ℓ).localize 1 E) ≤
          (localFibres p ℓ).localize 1 A := by
  haveI := (model p).functionField (relation p)
  obtain ⟨f,hf,hdiv⟩ := he
  have ha := affine_of_centered hE hdiv
  have hu : (model p).o'.ord f = 0 := by
    rw [←Curve.div_apply (k := ℚ),hdiv,centered,Finsupp.sub_apply,
      Finsupp.single_eq_of_ne (model p).distinct.symm,ho,sub_zero]
  let m := DiskHecke.multiplier p q
  let g := HeckeNorm.norm q f
  let A := sectionZeros g (m * E.deg)
  have hE' : sectionZeros f E.deg = E := by rw [sectionZeros,hdiv,centered,sub_add_cancel]
  have hdeg : A.deg = m * E.deg := by
    unfold A sectionZeros
    rw [map_add,deg_div,zero_add,Curve.Divisor.deg_single,(model p).deg_o,Nat.cast_one,mul_one]
  have ho' : A (model p).o' = 0 := by
    change (div ℚ g + Finsupp.single (model p).o (m * E.deg)) (model p).o' = 0
    rw [Finsupp.add_apply,Curve.div_apply,
      Finsupp.single_eq_of_ne (model p).distinct.symm,add_zero]
    exact HeckeNorm.other_norm_ord_of_unit q hu
  have hfirst : A (model p).o = m * E (model p).o := by
    change (div ℚ (HeckeNorm.norm q f) + Finsupp.single (model p).o (m * E.deg)) (model p).o = _
    rw [Finsupp.add_apply,Curve.div_apply,Finsupp.single_eq_same,
      HeckeNorm.norm_ord_of_unit q hu,degree_norm,←Curve.div_apply (k := ℚ),hdiv,
      centered,Finsupp.sub_apply,Finsupp.single_eq_same,mul_sub]
    exact sub_add_cancel _ _
  have hA : 0 ≤ A := by
    intro P
    by_cases hP : P = (model p).o
    · rw [hP,hfirst]
      exact mul_nonneg (DiskHecke.multiplier_nonneg p q) (hE _)
    change 0 ≤ (div ℚ g + Finsupp.single (model p).o (m * E.deg)) P
    rw [Finsupp.add_apply,Curve.div_apply,Finsupp.single_eq_of_ne hP,add_zero]
    exact P.valuation_le_one_iff.mp (HeckeNorm.preserve_affine q ha P hP)
  have hpr : isPrincipal (centered (model p).o A) := by
    refine ⟨g,HeckeNorm.norm_ne_zero q hf,?_⟩
    rw [centered,hdeg]
    exact (add_sub_cancel_right _ _).symm
  refine ⟨A,hA,ho',hdeg,hpr,?_⟩
  intro ℓ _ z
  by_cases hz : z.val = 0
  · have he' : z = origin ℓ := Subtype.ext hz
    subst z
    rw [DiskHecke.hecke_at_zero hp.out q _ (origin ℓ) rfl,Fibres.localize_at_origin,
      Fibres.localize_at_origin,hfirst]
    exact le_rfl
  · have h := norm_regular q ℓ hf ha E.deg (m * E.deg) (by rw [hE']; exact hE) hA z hz
    rw [hE'] at h
    exact h

theorem norm_word (hE : 0 ≤ E) (ho : E (model p).o' = 0)
    (he : isPrincipal (centered (model p).o E)) (w : Word) :
    ∃ A : Curve.Divisor ℚ (K p), 0 ≤ A ∧ A (model p).o' = 0 ∧
      A.deg = scale p w * E.deg ∧ isPrincipal (centered (model p).o A) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        act p w ((localFibres p ℓ).localize 1 E) ≤ (localFibres p ℓ).localize 1 A := by
  induction w with
  | nil => exact ⟨E,hE,ho,(one_mul _).symm,he,fun _ _ => le_rfl⟩
  | cons q w ih =>
    obtain ⟨B,hB,hBo,hBd,hBp,hBl⟩ := ih
    obtain ⟨A,hA,hAo,hAd,hAp,hAl⟩ := norm_one hB hBo hBp q
    refine ⟨A,hA,hAo,?_,hAp,?_⟩
    · rw [hAd,hBd,scale_cons,mul_assoc]
    intro ℓ _
    rw [act,LinearMap.comp_apply]
    exact ((hecke_mono q) (hBl ℓ)).trans (hAl ℓ)

end CuspZeros

end
end DiskNorm

section DiskSeparateSafe

/-!
The source j-coordinate at a noncentral disk point is algebraic and integral
at every place above p. Transport between completions only needs the minimal
polynomial of this one coordinate. Monicity at both ends of a prime edge
then gives the same condition at its other end.
-/

noncomputable section

open ColemanLog PhiPrime Polynomial

namespace CuspZeros

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {z : Disk ℓ}

/-- The centre is allowed. Away from the centre every rational conjugate
of the j-coordinate in C_p must be in the closed unit ball. -/
def Safe (p : ℕ) [Fact p.Prime] (z : Disk ℓ) : Prop :=
  z.val ≠ 0 → ∃ x : algebraicClosure ℚ ℂ_[ℓ], x.val = TateUnit.j z.val ∧
    ∀ τ : algebraicClosure ℚ ℂ_[ℓ] →ₐ[ℚ] ℂ_[p], ‖τ x‖ ≤ 1

theorem safe_of_zero (p : ℕ) [Fact p.Prime] (hz : z.val = 0) : Safe p z :=
  fun hn => (hn hz).elim

theorem safe_of_rat (p : ℕ) [Fact p.Prime] {a : ℚ}
    (he : TateUnit.j z.val = algebraMap ℚ ℂ_[ℓ] a) (ha : ‖(a : ℂ_[p])‖ ≤ 1) :
    Safe p z := by
  intro _
  refine ⟨algebraMap ℚ (algebraicClosure ℚ ℂ_[ℓ]) a, ?_, ?_⟩
  · exact he.symm
  · intro τ
    rw [τ.commutes]
    exact ha

/-- It suffices to match the image of a single element, even if the entire
residue field is larger than the field generated by the j-coordinate. -/
theorem Safe.norm_le_of_embedding (hs : Safe p z) (hz : z.val ≠ 0)
    {E : Type*} [Field E] [Algebra ℚ E] {a : E}
    (ι : E →ₐ[ℚ] ℂ_[ℓ]) (hι : TateUnit.j z.val = ι a) (τ : E →ₐ[ℚ] ℂ_[p]) :
    ‖τ a‖ ≤ 1 := by
  obtain ⟨x, hx, hbound⟩ := hs hz
  let j := (algebraicClosure ℚ ℂ_[ℓ]).val
  have hj : j x = ι a := hx.trans hι
  have he : minpoly ℚ x = minpoly ℚ (τ a) := by
    rw [← minpoly.algHom_eq j j.injective x, hj, minpoly.algHom_eq ι ι.injective,
      minpoly.algHom_eq τ τ.injective]
  have hroot : aeval (τ a) (minpoly ℚ x) = 0 := by rw [he, minpoly.aeval]
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun b => ⟨Algebra.IsIntegral.isIntegral b, IsAlgClosed.splits _⟩) hroot
  rw [← hσ]
  exact hbound σ

/-- Specialization as in `PhiHecke.integral_of_value` in PhiHeckeFinite, here written
directly in the `intEval` form used by the disk equation. -/
private theorem integral_root {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    {P : Polynomial (Polynomial ℤ)} (hm : P.Monic) (x : A) {y : L}
    (h : (P.map (intEval (algebraMap A L x))).eval y = 0) : IsIntegral A y := by
  refine ⟨P.map (intEval x), hm.map _, ?_⟩
  change aeval y (P.map (intEval x)) = 0
  rw [← eval_map_algebraMap, Polynomial.map_map, comp_intEval]
  exact h

theorem norm_le_one_of_monic {L : Type*} [NormedField L] [IsUltrametricDist L]
    {P : Polynomial (Polynomial ℤ)} (hm : P.Monic) {x y : L} (hx : ‖x‖ ≤ 1)
    (h : (P.map (intEval x)).eval y = 0) : ‖y‖ ≤ 1 := by
  let v := NormedField.valuation (K := L)
  have hx' : x ∈ v.valuationSubring := by
    change ‖x‖₊ ≤ 1
    exact hx
  have hint : IsIntegral v.valuationSubring y :=
    integral_root hm (⟨x, hx'⟩ : v.valuationSubring) h
  have hy : ‖y‖₊ ≤ 1 :=
    (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp hint
  exact hy

/-- A monic equation transfers both algebraicity and integrality at all p-adic embeddings. -/
theorem Safe.of_monic (hs : Safe p z) (hz : z.val ≠ 0) {w : Disk ℓ}
    {P : Polynomial (Polynomial ℤ)} (hm : P.Monic)
    (h : (P.map (intEval (TateUnit.j z.val))).eval (TateUnit.j w.val) = 0) :
    Safe p w := by
  intro _
  obtain ⟨x, hx, hbound⟩ := hs hz
  rw [← hx] at h
  have hint : IsIntegral (algebraicClosure ℚ ℂ_[ℓ]) (TateUnit.j w.val) :=
    integral_root hm x h
  have hy : TateUnit.j w.val ∈ algebraicClosure ℚ ℂ_[ℓ] :=
    mem_algebraicClosure_iff'.mpr (isIntegral_trans (R := ℚ) _ hint)
  let y : algebraicClosure ℚ ℂ_[ℓ] := ⟨TateUnit.j w.val, hy⟩
  have hxy : (P.map (intEval x)).eval y = 0 := by
    let j := (algebraicClosure ℚ ℂ_[ℓ]).val.toRingHom
    apply j.injective
    rw [map_eval_intEval, map_zero]
    exact h
  refine ⟨y, rfl, fun τ => ?_⟩
  have ht := congrArg τ.toRingHom hxy
  rw [map_eval_intEval, map_zero] at ht
  exact norm_le_one_of_monic hm (hbound τ) ht

/-- Both orientations use the same prime polynomial. This includes q = p and q = ℓ. -/
theorem safe_powerPoint_iff (p : ℕ) [Fact p.Prime] (q : Nat.Primes) (z : Disk ℓ) :
    Safe p (powerPoint z q.property.pos) ↔ Safe p z := by
  by_cases hz : z.val = 0
  · have hzq : (powerPoint z q.property.pos).val = 0 := by
      change z.val ^ q.val = 0
      rw [hz, zero_pow q.property.ne_zero]
    exact ⟨fun _ => safe_of_zero p hz, fun _ => safe_of_zero p hzq⟩
  haveI : Fact q.val.Prime := ⟨q.property⟩
  have h : ((Φ q.val).map (intEval (TateUnit.j z.val))).eval
      (TateUnit.j (powerPoint z q.property.pos).val) = 0 :=
    PhiDisk.power_root ℓ q.val hz z.property
  constructor
  · intro hs
    rw [Φ_swap_eval] at h
    exact hs.of_monic (pow_ne_zero q.val hz) (Φ_monic q.val) h
  · intro hs
    exact hs.of_monic hz (Φ_monic q.val) h

end CuspZeros

end
end DiskSeparateSafe

section DiskSeparateHecke

/-! Preservation of the p-integrality condition under prime words on signed divisors. -/

noncomputable section

open ColemanLog
open scoped Classical

namespace CuspZeros

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {d e : ColemanLog.Divisor ℓ}

def SafeSupport (p : ℕ) [Fact p.Prime] (d : ColemanLog.Divisor ℓ) : Prop :=
  ∀ z ∈ d.support, Safe p z

theorem SafeSupport.vanish (hd : SafeSupport p d) {z : Disk ℓ} (hn : ¬ Safe p z) :
    d z = 0 := by
  by_contra h
  exact hn (hd z (Finsupp.mem_support_iff.mpr h))

theorem SafeSupport.of_vanish (h : ∀ z : Disk ℓ, ¬ Safe p z → d z = 0) :
    SafeSupport p d := by
  intro z hz
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hz) (h z hn)

theorem SafeSupport.single {z : Disk ℓ} (hz : Safe p z) (m : ℤ) :
    SafeSupport p (Finsupp.single z m) := by
  refine SafeSupport.of_vanish fun w hw => Finsupp.single_eq_of_ne' ?_
  intro h
  exact hw (h ▸ hz)

theorem SafeSupport.add (hd : SafeSupport p d) (he : SafeSupport p e) :
    SafeSupport p (d + e) := by
  refine SafeSupport.of_vanish fun z hz => ?_
  rw [Finsupp.add_apply, hd.vanish hz, he.vanish hz, add_zero]

theorem SafeSupport.smul (hd : SafeSupport p d) (m : ℤ) : SafeSupport p (m • d) := by
  refine SafeSupport.of_vanish fun z hz => ?_
  rw [Finsupp.smul_apply, hd.vanish hz, smul_zero]

theorem SafeSupport.sum {ι : Type*} {s : Finset ι} {f : ι → ColemanLog.Divisor ℓ}
    (h : ∀ i ∈ s, SafeSupport p (f i)) : SafeSupport p (∑ i ∈ s, f i) := by
  refine SafeSupport.of_vanish fun z hz => ?_
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => (h i hi).vanish hz

theorem safe_rootPoint_iff (p : ℕ) [Fact p.Prime] (q : Nat.Primes) (z : Disk ℓ)
    (w : Polynomial.nthRootsFinset q.val z.val) :
    Safe p (DiskHecke.rootPoint z q.property.pos w) ↔ Safe p z := by
  have h := safe_powerPoint_iff p q (DiskHecke.rootPoint z q.property.pos w)
  rw [DiskHecke.power_rootPoint] at h
  exact h.symm

/-- Evaluate a coefficient outside the safe locus. Each contributing input is
outside as well, regardless of signs, coincidences of branches or q = p. -/
theorem SafeSupport.hecke (hd : SafeSupport p d) (q : Nat.Primes) :
    SafeSupport p (heckeDivisor p (q.val - 1) d) := by
  refine SafeSupport.of_vanish fun z hn => ?_
  have hz : z.val ≠ 0 := fun h => hn (safe_of_zero p h)
  rw [DiskHecke.hecke_coeff (Fact.out : p.Prime) q d z hz,
    hd.vanish (mt (safe_powerPoint_iff p q z).mp hn), zero_add]
  split
  · rfl
  · exact Finset.sum_eq_zero fun w _ => hd.vanish (mt (safe_rootPoint_iff p q z w).mp hn)

theorem SafeSupport.word (hd : SafeSupport p d) (w : List Nat.Primes) :
    SafeSupport p (DiskHecke.word p w d) := by
  induction w with
  | nil => exact hd
  | cons q w ih => exact ih.hecke q

theorem safe_word (p : ℕ) [Fact p.Prime] (w : List Nat.Primes)
    (hd : ∀ z ∈ d.support, Safe p z) :
    ∀ z ∈ (DiskHecke.word p w d).support, Safe p z :=
  SafeSupport.word (p := p) (d := d) hd w

end CuspZeros

end
end DiskSeparateHecke

section DiskSeparateFibres

/-! A safe point off the cusp excludes every point over the same place in the p-disk. -/

noncomputable section

open Curve ColemanLog CuspField DiskPoint
open scoped Classical

namespace CuspZeros

theorem safe_origin (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] : Safe p (origin ℓ) :=
  safe_of_zero p rfl

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y) (hJ : D.e D.x = PhiPrime.JOver ℚ)
    {Q : Place ℚ K} {z : Disk ℓ} {v : Disk p}

include hJ

/-- Even a single point in a possibly incomplete fibre gives a residue field
embedding with the prescribed value of the first coordinate. -/
theorem first_of_mem_fibres (P : Closed D) (hz : z ∈ (fibres D r ℓ).atPoint P.pt) :
    z.val ≠ 0 ∧ ∃ ι : P.F →ₐ[ℚ] ℂ_[ℓ], TateUnit.j z.val = ι P.first := by
  obtain ⟨hz₀, he⟩ := (located_closed D r P).mp ((mem_fibres D r).mp hz)
  let e : P.Geometric ℂ_[ℓ] := ⟨D.evalAffine r hz₀ z.property, he⟩
  obtain ⟨ι, hι⟩ := (P.geometric_bijective r ℂ_[ℓ]).2 e
  have ha : ∀ f, D.evalAffine r hz₀ z.property f = ι (P.evalA r f) :=
    fun f => congrArg (fun g : P.Geometric ℂ_[ℓ] => g.val f) hι.symm
  have hr := P.lift_affine r (D.evalR r hz₀ z.property) ι ha
  have hx : D.evalR r hz₀ z.property (xR D) = TateUnit.j z.val :=
    D.evalR_x r hz₀ z.property hJ
  exact ⟨hz₀, ι, hx.symm.trans (hr (xR D))⟩

theorem norm_first_le_of_safe (P : Closed D) (hz : z ∈ (fibres D r ℓ).atPoint P.pt)
    (hs : Safe p z) (τ : P.F →ₐ[ℚ] ℂ_[p]) : ‖τ P.first‖ ≤ 1 := by
  obtain ⟨hz₀, ι, hι⟩ := first_of_mem_fibres D r hJ P hz
  exact hs.norm_le_of_embedding hz₀ ι hι τ

/-- There is no common noncuspidal place with a safe ℓ-adic parameter
and any p-adic parameter. Neither fibre needs to be full. -/
theorem safe_fibres_disjoint (hQ : Q ≠ D.o) (hz : z ∈ (fibres D r ℓ).atPoint Q)
    (hs : Safe p z) (hv : v ∈ (fibres D r p).atPoint Q) : False := by
  have hloc := (mem_fibres D r).mp hz
  have hreg : Q.1 D.x ≤ 1 := (hloc.resolve_left (fun h => hQ h.1)).2.1
  let P : Closed D := ⟨Q, hreg⟩
  obtain ⟨hv₀, τ, hτ⟩ := first_of_mem_fibres D r hJ P hv
  have hle := norm_first_le_of_safe D r hJ P hz hs τ
  rw [← hτ, TateUnit.norm_j (norm_pos_iff.mpr hv₀) v.property] at hle
  exact ((one_lt_inv₀ (norm_pos_iff.mpr hv₀)).mpr v.property).not_ge hle

theorem fibres_empty_of_safe (hQ : Q ≠ D.o) (hz : z ∈ (fibres D r ℓ).atPoint Q)
    (hs : Safe p z) : (fibres D r p).atPoint Q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact safe_fibres_disjoint D r hJ hQ hz hs hv

end CuspZeros

end
end DiskSeparateFibres

section DiskSeparate

/-! Disjointness away from the cusp for the Hecke images of p-integral rational seeds. -/

noncomputable section

open Curve ColemanLog CuspField
open scoped Classical

namespace CuspZeros

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {d : ColemanLog.Divisor ℓ}

/-- A seed may have arbitrary signed multiplicity at the centre. -/
theorem safeSupport_of_rat (p : ℕ) [Fact p.Prime]
    (hd : ∀ z ∈ d.support, z.val ≠ 0 → ∃ a : ℚ,
      TateUnit.j z.val = algebraMap ℚ ℂ_[ℓ] a ∧ ‖(a : ℂ_[p])‖ ≤ 1) :
    SafeSupport p d := by
  intro z hz hn
  obtain ⟨a, he, ha⟩ := hd z hz hn
  exact safe_of_rat p he ha hn

variable {K : Type} [Field K] [Algebra ℚ K]
    (D : Model p K) (r : Relation p D.x D.y) (hJ : D.e D.x = PhiPrime.JOver ℚ)
    {Q : Place ℚ K} {z : Disk ℓ} {v : Disk p}

include hJ

theorem safe_word_fibres_disjoint (w : List Nat.Primes) (hd : SafeSupport p d)
    (hQ : Q ≠ D.o) (hz : z ∈ (fibres D r ℓ).atPoint Q)
    (hw : z ∈ (DiskHecke.word p w d).support) (hv : v ∈ (fibres D r p).atPoint Q) : False :=
  safe_fibres_disjoint D r hJ hQ hz (hd.word w z hw) hv

theorem safe_word_vanish (w : List Nat.Primes) (hd : SafeSupport p d)
    (hQ : Q ≠ D.o) (hz : z ∈ (fibres D r ℓ).atPoint Q)
    (hv : v ∈ (fibres D r p).atPoint Q) : DiskHecke.word p w d z = 0 :=
  (hd.word w).vanish fun hs => safe_fibres_disjoint D r hJ hQ hz hs hv

theorem safe_word_disjoint (w : List Nat.Primes) (hd : SafeSupport p d)
    (hQ : Q ≠ D.o) (hv : v ∈ (fibres D r p).atPoint Q) :
    Disjoint (DiskHecke.word p w d).support ((fibres D r ℓ).atPoint Q) := by
  exact Finset.disjoint_left.mpr fun _ hw hz =>
    safe_word_fibres_disjoint D r hJ w hd hQ hz hw hv

end CuspZeros

end
end DiskSeparate

section DiskLink

/-! Rational divisors of degree zero witnessing equality of two disk classes.
Both sides allow signs and arbitrary integer linear combinations. -/

open Curve ColemanLog CuspOperators
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {o : Place ℚ K}

def Linked (S : Fibres o p) (T : Fibres o ℓ)
    (u : ColemanLog.Divisor p) (v : ColemanLog.Divisor ℓ) : Prop :=
  ∃ A B : Curve.Divisor ℚ K, A.deg = 0 ∧ B.deg = 0 ∧
    S.Full A ∧ T.Full B ∧ S.localize 1 A = u ∧ T.localize 1 B = v ∧ isPrincipal (A-B)

namespace Linked
variable [IsFunctionField ℚ K] {S : Fibres o p} {T : Fibres o ℓ}
    {u u' : ColemanLog.Divisor p} {v v' : ColemanLog.Divisor ℓ}

theorem zero (S : Fibres o p) (T : Fibres o ℓ) : Linked S T 0 0 := by
  refine ⟨0,0,map_zero _,map_zero _,Fibres.Full.zero _,Fibres.Full.zero _,map_zero _,map_zero _,?_⟩
  rw [sub_self]; exact isPrincipal.zero

theorem add (h : Linked S T u v) (h' : Linked S T u' v') : Linked S T (u+u') (v+v') := by
  obtain ⟨A,B,ha,hb,sa,tb,rfl,rfl,hp⟩ := h
  obtain ⟨C,D,hc,hd,sc,td,rfl,rfl,hq⟩ := h'
  refine ⟨A+C,B+D,by rw [map_add,ha,hc,zero_add],by rw [map_add,hb,hd,zero_add],
    sa.add sc,tb.add td,map_add _ _ _,map_add _ _ _,?_⟩
  rw [add_sub_add_comm]
  exact hp.add hq

theorem smul (h : Linked S T u v) (m : ℤ) : Linked S T (m • u) (m • v) := by
  obtain ⟨A,B,ha,hb,sa,tb,rfl,rfl,hp⟩ := h
  refine ⟨m • A,m • B,by rw [map_zsmul,ha,smul_zero],by rw [map_zsmul,hb,smul_zero],
    sa.smul m,tb.smul m,map_smul _ _ _,map_smul _ _ _,?_⟩
  rw [←smul_sub]
  exact hp.smul m

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ColemanLog.Divisor p}
    {g : ι → ColemanLog.Divisor ℓ} (h : ∀ i ∈ s, Linked S T (f i) (g i)) :
    Linked S T (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem add_left (h : Linked S T u v) {A : Curve.Divisor ℚ K}
    (ha : S.Full A) (hp : isPrincipal A) : Linked S T (S.localize 1 A + u) v := by
  have h₀ : Linked S T (S.localize 1 A) 0 :=
    ⟨A,0,hp.degree,map_zero _,ha,Fibres.Full.zero _,rfl,map_zero _,by rwa [sub_zero]⟩
  simpa only [zero_add] using h₀.add h

end Linked

end CuspZeros

end
end DiskLink

section DiskNormSplit

/-! The degrees of the two disjoint disk images exhaust the whole norm
divisor. This produces rational cycles for the images even at a bad prime. -/

open Curve ColemanLog CuspOperators CuspField.ClassicalJ
open scoped Classical
noncomputable section
namespace CuspZeros

variable {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]
    {U X B : Curve.Divisor ℚ (K p)}

theorem norm_pure (hB : 0 ≤ B) (hf : (localFibres p p).Full B)
    (hb : isPrincipal (centered (model p).o B)) (w : Word) :
    ∃ G : Curve.Divisor ℚ (K p), G.deg = 0 ∧ (localFibres p p).Full G ∧ isPrincipal G ∧
      (localFibres p p).localize 1 G =
        act p w ((localFibres p p).localize 1 (centered (model p).o B)) := by
  have ho := Fibres.Full.off_other (model p) (relation p) hf
  obtain ⟨A,ha,_,hd,hpr,hl⟩ := norm_word hB ho hb w
  have he := (localFibres p p).full_of_degree ha (hl p) (by rw [hd,degree_act,hf.degree])
  refine ⟨centered (model p).o A,degree_centered (model p).deg_o _,
    he.1.centered (model p).deg_o,hpr,?_⟩
  rw [full_center he.1,he.2,offset_act,full_center hf]

theorem norm_disjoint (hX : X (model p).o = 0)
    (hs : SafeSupport p ((localFibres p ℓ).localize 1 X))
    (w : Word) (z : Disk ℓ) (hz : z ∈ (act p w ((localFibres p ℓ).localize 1 X)).support)
    (Q : Place ℚ (K p)) (hQ : z ∈ (localFibres p ℓ).atPoint Q) :
    (localFibres p p).atPoint Q = ∅ := by
  have hn : Q ≠ (model p).o := by
    intro h
    rw [h,Fibres.atOrigin,Finset.mem_singleton] at hQ
    apply Finsupp.mem_support_iff.mp hz
    rw [hQ,act_origin,Fibres.localize_at_origin,hX,mul_zero]
  rw [act_word] at hz
  exact fibres_empty_of_safe (model p) (relation p) (expansion_x p) hn hQ
    (hs.word w z hz)

theorem norm_split (hu : 0 ≤ U) (hx : 0 ≤ X) (hfu : (localFibres p p).Full U)
    (hfx : (localFibres p ℓ).Full X) (hX : X (model p).o = 0)
    (hs : SafeSupport p ((localFibres p ℓ).localize 1 X))
    (hpr : isPrincipal (centered (model p).o (U+X))) (w : Word) :
    Linked (localFibres p p) (localFibres p ℓ)
      (-act p w ((localFibres p p).localize 1 (centered (model p).o U)))
      (act p w ((localFibres p ℓ).localize 1 (centered (model p).o X))) := by
  haveI := (model p).functionField (relation p)
  let S := localFibres p p
  let T := localFibres p ℓ
  have ho : (U+X) (model p).o' = 0 := by
    rw [Finsupp.add_apply,Fibres.Full.off_other (model p) (relation p) hfu,
      Fibres.Full.off_other (model p) (relation p) hfx,add_zero]
  obtain ⟨A,ha,_,hd,hpa,hl⟩ := norm_word (add_nonneg hu hx) ho hpr w
  have hu' : act p w (S.localize 1 U) ≤ S.localize 1 A :=
    ((act_monotone w) (S.localize_mono 1 (le_add_of_nonneg_right hx))).trans (hl p)
  have hx' : act p w (T.localize 1 X) ≤ T.localize 1 A :=
    ((act_monotone w) (T.localize_mono 1 (le_add_of_nonneg_left hu))).trans (hl ℓ)
  obtain ⟨V,Y,_,_,he,hv,hy,hv₁,hy₁⟩ := S.split T ha
    (act_nonneg w (S.localize_pos hu 1)) (act_nonneg w (T.localize_pos hx 1))
    hu' hx' (by rw [hd,map_add,mul_add,degree_act,degree_act,hfu.degree,hfx.degree])
    (norm_disjoint hX hs w)
  have hv₀ := hv.centered (model p).deg_o
  have hy₀ := hy.centered (model p).deg_o
  refine ⟨-centered (model p).o V,centered (model p).o Y,
    by rw [map_neg,degree_centered (model p).deg_o,neg_zero],degree_centered (model p).deg_o _,
    hv₀.neg,hy₀,?_,?_,?_⟩
  · rw [map_neg,full_center hv,hv₁,offset_act,full_center hfu]
  · rw [full_center hy,hy₁,offset_act,full_center hfx]
  · rw [he,centered_add] at hpa
    rw [sub_eq_add_neg,←neg_add]
    exact hpa.neg

end CuspZeros

end
end DiskNormSplit
