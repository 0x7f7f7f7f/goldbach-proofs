import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ZeroMoments
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.InverseSplitting
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeTests
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOperators
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeDivisors

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.UniformOperator in the Goldbach archive (Apache-2.0).

section DiskOrthogonal

/-!
Orthogonality of the Coleman logarithmic differential is obtained from
exact trace identities for complete fibres on a single fixed disk.
-/

open Curve PrincipalPart CuspField CuspEval MazurQuotient DiskLog Filter
open scoped Topology Classical LaurentSeries PowerSeries
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)
    (hJ : D.e D.x = PhiPrime.JOver ℚ) (hl : 11 ≤ p)
    (law : AbsoluteLaw p) {H : Test p} (ht : CMTest H)
    {n : ℕ} {f : D.o.affineRing}

theorem affine_perturb (hp : PoleLE (D.e f.val) n) (m : ℕ) :
    ∃ g : D.o.affineRing, PoleLE (D.e g.val) n ∧
      extend p (D.e g.val) = 1 + (m : ℂ_[p]) • extend p (D.e f.val) := by
  let g := (1 : D.o.affineRing) + m • f
  have he : D.e g.val = 1 + m • D.e f.val := by
    change D.e (D.o.affineRing.val (1 + m • f)) = _
    rw [map_add,map_one,map_nsmul,map_add,map_one,map_nsmul]
    rfl
  refine ⟨g,?_,?_⟩
  · intro i hi
    rw [he,HahnSeries.coeff_add,HahnSeries.coeff_smul,hp i hi,smul_zero,add_zero]
    rw [HahnSeries.coeff_one, if_neg (by omega)]
  rw [he,map_add,map_one,map_nsmul,←Nat.cast_smul_eq_nsmul ℂ_[p]]

include r hJ hl law ht

theorem perturb_log (hp : PoleLE (D.e f.val) n) {ρ e : ℝ} (hρ : ρ < 1)
    (hF : DiskDivision.Bound ρ (clearRat p n (D.e f.val)) e)
    (m : ℕ) (he : ‖(m : ℂ_[p])‖ * e < ρ ^ n) :
    HasLog ρ (differential (nextCoeffs
      (ColemanLog.coeffs (YapNorm.logDerivative (YapNorm.coleman H.series)))))
      (1 + (m : ℂ_[p]) • extend p (D.e f.val)) 0 := by
  obtain ⟨g,hg,heq⟩ := affine_perturb D hp m
  rw [←heq]
  refine prepared_test D r hJ hl law ht hg (hF.smul (m : ℂ_[p])) he hρ ?_
  rw [heq,mul_add,mul_one,←HahnSeries.C_mul_eq_smul,mul_left_comm,clear_identity p hp,
    HahnSeries.C_mul_eq_smul,PowerSeries.coe_add,PowerSeries.coe_pow,PowerSeries.coe_smul]
  rfl

theorem pair_zero (f : D.o.affineRing) :
    pair (D.e f.val) (ColemanLog.coeffs (YapNorm.logDerivative (YapNorm.coleman H.series))) = 0 := by
  let ρ : ℝ := 1/2
  have hρ : 0 < ρ := by norm_num [ρ]
  have h₁ : ρ < 1 := by norm_num [ρ]
  obtain ⟨n,hn⟩ := exists_pole (D.e f.val)
  obtain ⟨M,hM⟩ := InverseSplit.bounded_column p hρ h₁.le
    (D.both_bounded_affine r f.property).1
  let a := ColemanLog.coeffs (YapNorm.logDerivative (YapNorm.coleman H.series))
  have hD := Bound.differential hρ h₁.le (shifted_bound (ColemanLog.norm_coeffs_le_one
    (YapNorm.logDerivative (YapNorm.coleman H.series))))
  have hh : test (differential (nextCoeffs a)) (extend p (D.e f.val)) = 0 := by
    apply log_linear hM hD
    have hF := DiskDivision.Bound.of_restricted hρ (D.restricted_clearAffine r p f n hρ h₁)
    have hsmall := (tendsto_exponent p).norm.mul_const
      (DiskDivision.size ρ (clearRat p n (D.e f.val)))
    rw [norm_zero,zero_mul] at hsmall
    filter_upwards [hsmall.eventually (gt_mem_nhds (pow_pos hρ n))] with t he
    exact perturb_log D r hJ hl law ht hn h₁ hF _ he
  rw [test_apply,shifted_differential] at hh
  rw [pair_eq_constant]
  exact hh

theorem differential_mem :
    ColemanLog.coeffs (YapNorm.logDerivative (YapNorm.coleman H.series)) ∈
      orthogonal D.tests ℂ_[p] := by
  apply mem_orthogonal.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact pair_zero D r hJ hl law ht ⟨f,hf⟩

omit ht in
theorem coleman_mem (F : CMPeriod.TestPair p) :
    F.colemanCoeffs ∈ orthogonal D.tests ℚ_[p] := by
  apply mem_orthogonal.mpr
  intro f hf
  have h := mem_orthogonal.mp (differential_mem D r hJ hl law F.is_cm) f hf
  apply (map_eq_zero_iff (algebraMap ℚ_[p] ℂ_[p]) (algebraMap ℚ_[p] ℂ_[p]).injective).mp
  simp only [pair,Finsupp.sum,map_sum,map_mul,map_ratCast]
  exact h

end CuspZeros

end
end DiskOrthogonal

section DiskOperator

/-!
One integer operator annihilates the disk integrals over all complete
rational fibres. The same reciprocities are used on the translated
CM tests, so no assertion about the fields of a translated point is
required in constructing the operator.
-/

open PrincipalPart CuspOperators ColemanLog MazurQuotient HeckeDual
open scoped Classical LaurentSeries TensorProduct IsMulCommutative
noncomputable section
namespace CuspZeros

variable {p ℓ c : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]
    {F : Set ℚ⸨X⸩} (h : Stable p F) (hF : HasPoles F c)

def combo (p : ℕ) (s : Finset Word) (b : Word → ℤ) (d : Divisor ℓ) : Divisor ℓ :=
  ∑ w ∈ s, b w • onDivisors (diskPrime p) w d

theorem word_pair (d : Divisor ℓ) (w : Word) (v : ℂ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :
    diskPairing hF ℓ (onDivisors (diskPrime p) w d) v =
      diskPairing hF ℓ d ((h.word ℚ w).baseChange ℂ_[ℓ] v) :=
  h.pair_word (P := fun _ => True) (C := diskPrime p) (diskPairing hF ℓ)
    (fun _ _ _ => trivial) (fun e _ => h.integral_prime hF hp.out e) d trivial w v

theorem combo_pair (s : Finset Word) (b : Word → ℤ) (d : Divisor ℓ)
    (v : ℂ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :
    diskPairing hF ℓ (combo p s b d) v =
      diskPairing hF ℓ d ((∑ w ∈ s, b w • h.word ℚ w).baseChange ℂ_[ℓ] v) := by
  let S := h.system hF
  have he : S.act (∑ w ∈ s, b w • S.T w) = ∑ w ∈ s, b w • h.word ℚ w := by
    simp only [map_sum,map_zsmul]
    rfl
  rw [←he]
  change _ = diskPairing hF ℓ d (S.actK ℂ_[ℓ] (∑ w ∈ s, b w • S.T w) v)
  simp only [combo,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
    word_pair h hF]
  rfl

include h in
theorem word_primitive (T : CMPeriod.TestPair p)
    (ω : ℚ_[p] ⊗[ℚ] (orthogonal F ℚ)) (he : CuspOperators.sequence F ℚ_[p] ω = T.colemanCoeffs)
    (d : Divisor p) (w : Word) :
    diskPairing hF p (onDivisors (diskPrime p) w d) (liftWeight ℂ_[p] ω) =
      moment (primitiveOf (T.wordTest w).test) d := by
  rw [word_pair h hF]
  let S := h.system hF
  change diskPairing hF p d (S.actK ℂ_[p] (S.T w) (liftWeight ℂ_[p] ω)) = _
  rw [←S.liftWeight_act ℂ_[p] (S.T w) ω]
  have hv : CuspOperators.sequence F ℚ_[p] (S.actK ℚ_[p] (S.T w) ω) =
      (T.wordTest w).colemanCoeffs := by
    change CuspOperators.sequence F ℚ_[p] ((h.word ℚ w).baseChange ℚ_[p] ω) = _
    rw [h.sequence_word]
    exact T.wordTest_coeffs h (baseChange F ℚ_[p] ω) he w
  rw [diskPairing,moment_primitive,
    liftWeight_coeffs _ (YapNorm.logDerivative (YapNorm.coleman (T.wordTest w).test.series)) hv]
  rfl

theorem operator_of_test (T : CMPeriod.TestPair p)
    (ht : T.colemanCoeffs ∈ orthogonal F ℚ_[p])
    (hne : YapNorm.logDerivative (YapNorm.coleman T.test.series) ≠ 0) :
    ∃ (s : Finset Word) (b : Word → ℤ),
      (∑ w ∈ s, b w • h.word ℚ w) ≠ 0 ∧
      ∀ d : Divisor p, (∀ w, moment (primitiveOf (T.wordTest w).test) d = 0) →
        ∀ v, diskPairing hF p (combo p s b d) v = 0 := by
  letI := hF.finiteDimensional ℚ
  let S := h.system hF
  obtain ⟨ω,he,hω,hrel⟩ := T.exists_word_weight h hF ht hne
  obtain ⟨s,b,hn,hk⟩ := S.exists_integer_killer hω
  refine ⟨s,b,?_,?_⟩
  · have H : S.act (∑ w ∈ s, b w • S.T w) ≠ 0 :=
      fun hx => hn (S.faithful (hx.trans (map_zero S.act).symm))
    simp only [map_sum,map_zsmul] at H
    exact H
  · intro d hd
    exact S.divisor_zero ℂ_[p] hrel hk (onDivisors (diskPrime p)) (diskPairing hF p) d
      (word_pair h hF d) (fun w => (word_primitive h hF T ω he d w).trans (hd w))

variable {K : Type} [Field K] [Algebra ℚ K] (D : CuspField.Model p K)
    (r : CuspField.Relation p D.x D.y)

theorem integer_operator (hJ : D.e D.x = PhiPrime.JOver ℚ) (hl : 23 ≤ p)
    (law : AbsoluteLaw p) (hs : Stable p D.tests) :
    ∃ (s : Finset Word) (b : Word → ℤ),
      (∑ w ∈ s, b w • hs.word ℚ w) ≠ 0 ∧
      ∀ (E : Curve.Divisor ℚ K) (ρ : ℝ), 0 ≤ E → (fibres D r p).count ρ E = E.deg →
        ∀ v, diskPairing (D.hasPoles r) p (combo p s b ((fibres D r p).localize ρ E)) v = 0 := by
  obtain ⟨T,hT⟩ := CMPeriod.TestPair.exists_nontrivial (p := p) hl
  have h₀ : 11 ≤ p := by omega
  obtain ⟨s,b,hb,hv⟩ := operator_of_test hs (D.hasPoles r) T (coleman_mem D r hJ h₀ law T) hT
  exact ⟨s,b,hb,fun E ρ hE hc => hv _ (fun w =>
    complete_zero D r hJ h₀ law (T.wordTest w).is_cm hE hc)⟩

end CuspZeros

end
end DiskOperator

section DiskBridge

/-! From linear equivalence before applying the correspondence to rational
representatives on the two disks after it. -/

open Curve ColemanLog CuspOperators CuspField.ClassicalJ
open scoped Classical
noncomputable section
namespace CuspZeros

variable {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]
    {R X : Curve.Divisor ℚ (K p)}

theorem link_word (hr : 0 ≤ R) (hx : 0 ≤ X)
    (hfr : (localFibres p p).Full R) (hfx : (localFibres p ℓ).Full X)
    (hX : X (model p).o = 0) (hs : SafeSupport p ((localFibres p ℓ).localize 1 X))
    (hpr : isPrincipal (centered (model p).o X - centered (model p).o R)) (w : Word) :
    Linked (localFibres p p) (localFibres p ℓ)
      (act p w ((localFibres p p).localize 1 (centered (model p).o R)))
      (act p w ((localFibres p ℓ).localize 1 (centered (model p).o X))) := by
  haveI := (model p).functionField (relation p)
  let S := localFibres p p
  obtain ⟨η,hη,hη',hsr⟩ := finite_radius (S.localize 1 R)
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hη'
  obtain ⟨B,hle,_,hbp,hfb,_⟩ := clear_small (model p) (relation p) (expansion_x p)
    hr (hfr.small_count hr hsr) hη hρ hρ'
  have he : isPrincipal (centered (model p).o (B-R+X)) := by
    rw [centered_add,centered_sub]
    have hx' := hbp.add hpr
    convert hx' using 1
    abel
  have hm := norm_split (sub_nonneg.mpr hle) hx (hfb.sub hfr) hfx hX hs he w
  obtain ⟨G,_,hg,hgp,hgl⟩ := norm_pure (hr.trans hle) hfb hbp w
  have hh := hm.add_left hg hgp
  rw [hgl,centered_sub,map_sub,map_sub] at hh
  have hcancel {A : Type} [AddCommGroup A] (x y : A) : x + -(x-y) = y := by abel
  rwa [hcancel] at hh

theorem link_combo (hr : 0 ≤ R) (hx : 0 ≤ X)
    (hfr : (localFibres p p).Full R) (hfx : (localFibres p ℓ).Full X)
    (hX : X (model p).o = 0) (hs : SafeSupport p ((localFibres p ℓ).localize 1 X))
    (hpr : isPrincipal (centered (model p).o X - centered (model p).o R))
    (s : Finset Word) (b : Word → ℤ) :
    Linked (localFibres p p) (localFibres p ℓ)
      (combo p s b ((localFibres p p).localize 1 (centered (model p).o R)))
      (combo p s b ((localFibres p ℓ).localize 1 (centered (model p).o X))) := by
  haveI := (model p).functionField (relation p)
  refine Linked.sum fun w _ => Linked.smul ?_ _
  simpa only [act_disk] using link_word hr hx hfr hfx hX hs hpr w

theorem link_vanish {u : ColemanLog.Divisor p} {v : ColemanLog.Divisor ℓ}
    (hl : Linked (localFibres p p) (localFibres p ℓ) u v)
    (h : ∀ A : Curve.Divisor ℚ (K p), A.deg = 0 → (localFibres p p).Full A →
      (localFibres p p).localize 1 A = u → isPrincipal A) :
    ∀ w, diskPairing ((model p).hasPoles (relation p)) ℓ v w = 0 := by
  haveI := (model p).functionField (relation p)
  obtain ⟨A,B,ha,_,hfa,hfb,he,rfl,hpr⟩ := hl
  have hb : isPrincipal B := by
    simpa only [sub_sub_cancel] using (h A ha hfa he).sub hpr
  exact principal_zero (model p) (relation p) (expansion_x p) hb hfb

end CuspZeros

end
end DiskBridge
