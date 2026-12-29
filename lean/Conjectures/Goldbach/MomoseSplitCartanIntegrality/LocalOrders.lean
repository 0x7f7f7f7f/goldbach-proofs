import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisionTheorem
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalOrders in the Goldbach archive (Apache-2.0).

section DiskAtOrigin

/-! The order at zero of a cleared expansion includes the pole allowance. -/

open PrincipalPart PowerSeries DiskDivision CuspEval
open scoped LaurentSeries Classical
noncomputable section
namespace CuspZeros

variable {ℓ : ℕ} [Fact ℓ.Prime] {ρ : ℝ} {n m : ℕ}

theorem value_zero_eq (F : PowerSeries ℂ_[ℓ]) :
    diskValue F 0 = coeff 0 F := by
  rw [diskValue,tsum_eq_single 0]
  · simp
  · intro i hi
    rw [zero_pow hi,mul_zero]

theorem at_origin {f : ℚ⸨X⸩} (hf : f ≠ 0) (hp : PoleLE f n)
    (ho : HasOrder ρ (clearRat ℓ n f) 0 m) : (m : ℤ) = f.order + n := by
  obtain ⟨U,_,hU,he⟩ := ho
  rw [value_zero_eq] at hU
  rw [map_zero,sub_zero] at he
  have hc (i : ℕ) : algebraMap ℚ ℂ_[ℓ] (f.coeff ((i:ℤ)-n)) =
      if m ≤ i then coeff (i-m) U else 0 := by
    rw [←coeff_clearRat,he,coeff_X_pow_mul']
  have hm := hc m
  rw [if_pos le_rfl,tsub_self] at hm
  have h₁ : f.order ≤ (m:ℤ)-n := by
    by_contra! hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt,map_zero] at hm
    exact hU hm.symm
  have h₂ : (m:ℤ)-n ≤ f.order := by
    apply (HahnSeries.le_order_iff_forall hf).mpr
    intro i hi
    by_cases hl : i < -(n:ℤ)
    · exact hp i hl
    have ht : ((i+n).toNat:ℤ)-n = i := by omega
    have h := hc (i+n).toNat
    rw [ht,if_neg (by omega)] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ ℂ_[ℓ]).injective).mp h
  omega

end CuspZeros

end
end DiskAtOrigin

section DiskOrderBasic

/-!
Division at an interior point and cancellation of a factor nonzero there.
The latter does not require the factor to be invertible on the whole disk.
-/

noncomputable section
open PowerSeries DiskDivision

namespace DiskOrder

variable {L : Type*} [NormedField L] {ρ B : ℝ} {z : L} {F G U : PowerSeries L}

theorem restricted_X_pow (ρ : ℝ) (n : ℕ) : IsRestricted ρ (X ^ n : PowerSeries L) := by
  simpa only [Polynomial.coe_pow, Polynomial.coe_X] using
    restricted_poly ρ ((Polynomial.X : Polynomial L) ^ n)

theorem value_X_pow (z : L) (n : ℕ) : diskValue (X ^ n) z = z ^ n := by
  simpa only [Polynomial.coe_pow, Polynomial.coe_X, Polynomial.eval_pow, Polynomial.eval_X]
    using diskValue_poly ((Polynomial.X : Polynomial L) ^ n) z

theorem value_C (z a : L) : diskValue (C a) z = a := by
  simpa only [Polynomial.coe_C, Polynomial.eval_C] using diskValue_poly (Polynomial.C a) z

theorem restricted_linear (ρ : ℝ) (z : L) : IsRestricted ρ (X - C z) := by
  have h := restricted_poly ρ (Polynomial.X - Polynomial.C z)
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] at h
  exact h

theorem value_linear (z : L) : diskValue (X - C z) z = 0 := by
  have h := diskValue_poly (Polynomial.X - Polynomial.C z) z
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self] at h
  exact h

theorem restrict_order {σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ) {m : ℕ}
    (ho : HasOrder σ F z m) : HasOrder ρ F z m := by
  obtain ⟨H,hH,hu,he⟩ := ho
  refine ⟨H,(isRestricted_iff' ρ H).mpr ?_,hu,he⟩
  exact squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hρ i))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ h i) (norm_nonneg _))
    ((isRestricted_iff' σ H).mp hH)

variable [IsUltrametricDist L] [CompleteSpace L]

/-- In division by X-z the remainder is the value at z. -/
theorem linear_division (hz : ‖z‖ < ρ) (hF : Bound ρ F B) :
    ∃ Q : PowerSeries L, Bound ρ Q (B / ρ) ∧
      F = (X - C z) * Q + C (diskValue F z) := by
  have hE := (Bound.const hF.pos z).neg
  have hlt : ‖z‖ < ρ ^ 1 := by simpa only [pow_one] using hz
  let Q := quotient 1 (-C z) F
  let P := remainder 1 (-C z) F
  have hQ : Bound ρ Q (B / ρ) := by
    simpa only [pow_one] using quotient_bound hE hlt hF
  have hd : F = (X - C z) * Q + (P : PowerSeries L) := by
    simpa only [pow_one, sub_eq_add_neg] using division hE hlt hF
  have hv : diskValue F z = P.eval z := by
    rw [hd, diskValue_add ((restricted_linear ρ z).mul hQ.restricted) (restricted_poly ρ P) hz.le,
      diskValue_mul (restricted_linear ρ z) hQ.restricted hz.le, value_linear, zero_mul,
      zero_add, diskValue_poly]
  have hp : P.natDegree = 0 := by
    by_cases h : P = 0
    · rw [h, Polynomial.natDegree_zero]
    exact Nat.lt_one_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h).mpr
      (remainder_degree 1 (-C z) F))
  have he : (P : PowerSeries L) = C (diskValue F z) := by
    rw [hv, Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.eval_C, Polynomial.coe_C]
  exact ⟨Q,hQ,hd.trans (by rw [he])⟩

theorem divide_zero (hz : ‖z‖ < ρ) (hF : IsRestricted ρ F) (hf : diskValue F z = 0) :
    ∃ Q : PowerSeries L, IsRestricted ρ Q ∧ F = (X - C z) * Q := by
  obtain ⟨Q,hQ,he⟩ := linear_division hz
    (Bound.of_restricted ((norm_nonneg z).trans_lt hz) hF)
  rw [hf, map_zero, add_zero] at he
  exact ⟨Q,hQ.restricted,he⟩

omit [IsUltrametricDist L] [CompleteSpace L] in
theorem order_zero (hF : IsRestricted ρ F) (hf : diskValue F z ≠ 0) :
    HasOrder ρ F z 0 := ⟨F,hF,hf,by rw [pow_zero, one_mul]⟩

theorem order_mul {m n : ℕ} (hz : ‖z‖ ≤ ρ) (hf : HasOrder ρ F z m)
    (hg : HasOrder ρ G z n) : HasOrder ρ (F * G) z (m + n) := by
  obtain ⟨H,hH,hh,he⟩ := hf
  obtain ⟨J,hJ,hj,hj'⟩ := hg
  refine ⟨H * J,hH.mul hJ,?_,by rw [he,hj',pow_add,mul_mul_mul_comm]⟩
  rw [diskValue_mul hH hJ hz]
  exact mul_ne_zero hh hj

theorem order_cancel {m : ℕ} (hz : ‖z‖ < ρ) (hF : IsRestricted ρ F)
    (hU : IsRestricted ρ U) (hu : diskValue U z ≠ 0) (ho : HasOrder ρ (F * U) z m) :
    HasOrder ρ F z m := by
  induction m generalizing F with
  | zero =>
    obtain ⟨H,_,hn,he⟩ := ho
    rw [pow_zero, one_mul] at he
    apply order_zero hF
    intro h
    apply hn
    rw [← he, diskValue_mul hF hU hz.le, h, zero_mul]
  | succ m ih =>
    obtain ⟨H,hH,hn,he⟩ := ho
    rw [pow_succ', mul_assoc] at he
    have hf : diskValue F z = 0 := by
      by_contra hv
      have h0 : HasOrder ρ (F * U) z 0 := order_mul hz.le (order_zero hF hv) (order_zero hU hu)
      have h1 : HasOrder ρ (F * U) z (m + 1) :=
        ⟨H,hH,hn,by rw [pow_succ', mul_assoc]; exact he⟩
      exact Nat.succ_ne_zero m (h1.unique h0 hz.le)
    obtain ⟨Q,hQ,hq⟩ := divide_zero hz hF hf
    have hlin : (X - C z : PowerSeries L) ≠ 0 := by
      intro h
      have h1 := congrArg (coeff 1) h
      simp at h1
    rw [hq, mul_assoc] at he
    obtain ⟨J,hJ,hj,he'⟩ := ih hQ ⟨H,hH,hn,mul_left_cancel₀ hlin he⟩
    exact ⟨J,hJ,hj,by rw [hq,he',pow_succ',mul_assoc]⟩

end DiskOrder

end
end DiskOrderBasic

section DiskOrderSimple

/-!
A pole of order d with integral coefficients and leading coefficient 1
is unramified throughout the punctured disk when d has norm 1.
Only the polynomial difference of powers needs to be differentiated.
-/

noncomputable section
open PowerSeries DiskDivision

namespace DiskOrder

variable {L : Type*} [NormedField L] {ρ : ℝ} {z c : L} {d : ℕ} {F : PowerSeries L}

theorem power_difference (ρ : ℝ) (z : L) (d : ℕ) :
    ∃ H : PowerSeries L, IsRestricted ρ H ∧
      X ^ d - C (z ^ d) = (X - C z) * H ∧ diskValue H z = (d : L) * z ^ (d-1) := by
  have h : (Polynomial.X ^ d - Polynomial.C (z ^ d)).IsRoot z := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_self]
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr h
  refine ⟨Q,restricted_poly ρ Q,?_,?_⟩
  · have hc := congrArg (fun P : Polynomial L => (P : PowerSeries L)) hQ
    change ((Polynomial.X ^ d - Polynomial.C (z ^ d) : Polynomial L) : PowerSeries L) =
      (((Polynomial.X - Polynomial.C z) * Q : Polynomial L) : PowerSeries L) at hc
    rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
      Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] at hc
    exact hc
  · have he := congrArg (fun P : Polynomial L => (Polynomial.derivative P).eval z) hQ
    rw [diskValue_poly]
    simpa only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, sub_zero, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, sub_self, zero_mul, add_zero] using he.symm

variable [IsUltrametricDist L]

theorem exists_unit_degree (L : Type*) [NormedField L] [IsUltrametricDist L] (m : ℕ) :
    ∃ d : ℕ, m ≤ d ∧ ‖(d : L)‖ = 1 := by
  rcases (IsUltrametricDist.norm_natCast_le_one L m).eq_or_lt with he | hlt
  · exact ⟨m,le_rfl,he⟩
  refine ⟨m+1,Nat.le_succ m,?_⟩
  have hn : ‖(m : L)‖ < ‖(1 : L)‖ := by rwa [norm_one]
  rw [Nat.cast_add, Nat.cast_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne,
    max_eq_right hn.le, norm_one]

private theorem small_product (hz : ‖z‖ < ρ) {x : L} (hx : ‖x‖ ≤ 1 / ρ) :
    ‖z * x‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg z)).trans_lt
    (by rw [← mul_div_assoc, mul_one]; exact (div_lt_one ((norm_nonneg z).trans_lt hz)).mpr hz)

variable [CompleteSpace L]

private theorem value_sub {G : PowerSeries L} (hF : IsRestricted ρ F)
    (hG : IsRestricted ρ G) (hz : ‖z‖ ≤ ρ) :
    diskValue (F - G) z = diskValue F z - diskValue G z := by
  have hn : diskValue (-G) z = -diskValue G z := by
    simp only [diskValue, map_neg, neg_mul, tsum_neg]
  rw [sub_eq_add_neg, diskValue_add hF hG.neg hz, hn, sub_eq_add_neg]

/-- The contribution of the divided difference of the integral part has
norm at most 1/ρ. That of c X^d has norm 1/‖z‖, strictly larger. -/
theorem simple_zero (hz : ‖z‖ < ρ) (hF : Bound ρ F 1) (h0 : constantCoeff F = 1)
    (hd : 0 < d) (hu : ‖(d : L)‖ = 1) (hc : diskValue F z = z ^ d * c) :
    HasOrder ρ (F - X ^ d * C c) z 1 := by
  obtain ⟨Q,hQ,hq⟩ := linear_division hz hF
  obtain ⟨H,hH,hh,hv⟩ := power_difference ρ z d
  refine ⟨Q - H * C c,hQ.restricted.sub (hH.mul (isRestricted_C ρ c)),?_,?_⟩
  · have ht : ‖z * constantCoeff Q‖ < 1 := by
      apply small_product hz
      simpa only [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] using hQ.le 0
    have hs : 1 = -(z * constantCoeff Q) + diskValue F z := by
      have he := congrArg (constantCoeff (R := L)) hq
      rw [h0, map_add, map_mul, map_sub, constantCoeff_X, constantCoeff_C, constantCoeff_C,
        zero_sub, neg_mul] at he
      exact he
    have hval : ‖diskValue F z‖ = 1 := by
      apply le_antisymm (hF.norm_diskValue_le hz.le)
      by_contra! h
      have hl := (IsUltrametricDist.norm_add_le_max (-(z * constantCoeff Q))
        (diskValue F z)).trans_lt (max_lt (by rwa [norm_neg]) h)
      rw [← hs, norm_one] at hl
      exact lt_irrefl _ hl
    intro he
    have hn : diskValue Q z = diskValue H z * c := by
      rw [value_sub hQ.restricted (hH.mul (isRestricted_C ρ c)) hz.le,
        diskValue_mul hH (isRestricted_C ρ c) hz.le, value_C] at he
      exact sub_eq_zero.mp he
    have heq : z * diskValue Q z = (d : L) * diskValue F z := by
      rw [hn, hv, hc, show z ^ d = z * z ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd]]
      ring
    have hl := small_product hz (hQ.norm_diskValue_le hz.le)
    rw [heq, norm_mul, hu, hval, one_mul] at hl
    exact lt_irrefl _ hl
  · rw [pow_one, mul_sub, ← mul_assoc (X - C z) H (C c), ← hh, hq, hc, map_mul]
    ring

end DiskOrder

end
end DiskOrderSimple

section DiskOrderLaurent

/-!
Orders on the punctured disk. Clearing a pole is expressed by an equality
of Laurent series, so it is independent of the chosen formula for the
power series. All exponents used for clearing are natural numbers.
-/

noncomputable section
open PowerSeries DiskDivision
open scoped LaurentSeries

namespace DiskOrder

variable {L : Type*} [NormedField L] {ρ : ℝ} {z a b : L}
    {x y : L⸨X⸩} {d e m n : ℕ} {F G : PowerSeries L}

/-- A restricted representative of a Laurent series after multiplication by X^d. -/
structure Rep (ρ : ℝ) (x : L⸨X⸩) (d : ℕ) (F : PowerSeries L) : Prop where
  restricted : IsRestricted ρ F
  eq : HahnSeries.ofPowerSeries ℤ L F = HahnSeries.single (d : ℤ) 1 * x

def HasValue (ρ : ℝ) (z : L) (x : L⸨X⸩) (a : L) : Prop :=
  ∃ d F, Rep ρ x d F ∧ diskValue F z = z ^ d * a

def LaurentOrder (ρ : ℝ) (z : L) (x : L⸨X⸩) (m : ℕ) : Prop :=
  ∃ d F, Rep ρ x d F ∧ HasOrder ρ F z m

theorem Rep.cross (hf : Rep ρ x d F)
    (hg : HahnSeries.ofPowerSeries ℤ L G = HahnSeries.single (e : ℤ) 1 * x) :
    X ^ e * F = X ^ d * G := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_X_pow,
    hf.eq, hg, mul_left_comm]

theorem HasValue.const (ρ : ℝ) (z a : L) : HasValue ρ z (HahnSeries.C a) a := by
  refine ⟨0,C a,⟨isRestricted_C ρ a,?_⟩,by rw [value_C,pow_zero,one_mul]⟩
  rw [HahnSeries.ofPowerSeries_C,Nat.cast_zero,← HahnSeries.C_apply,map_one,one_mul]

theorem HasValue.order_zero (h : HasValue ρ z x a) (hz : z ≠ 0) (ha : a ≠ 0) :
    LaurentOrder ρ z x 0 := by
  obtain ⟨d,F,hF,he⟩ := h
  exact ⟨d,F,hF,DiskOrder.order_zero hF.restricted (he.trans_ne (mul_ne_zero (pow_ne_zero d hz) ha))⟩

variable [IsUltrametricDist L]

theorem Rep.mul (hf : Rep ρ x d F) (hg : Rep ρ y e G) : Rep ρ (x*y) (d+e) (F*G) := by
  refine ⟨hf.restricted.mul hg.restricted,?_⟩
  rw [map_mul, hf.eq, hg.eq, mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul,
    Nat.cast_add]

theorem Rep.shift (hf : Rep ρ x d F) (e : ℕ) : Rep ρ x (e+d) (X^e * F) := by
  refine ⟨(restricted_X_pow ρ e).mul hf.restricted,?_⟩
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, hf.eq, ← mul_assoc, HahnSeries.single_mul_single,
    one_mul, Nat.cast_add]

theorem Rep.add (hf : Rep ρ x d F) (hg : Rep ρ y d G) : Rep ρ (x+y) d (F+G) :=
  ⟨hf.restricted.add hg.restricted,by rw [map_add, hf.eq, hg.eq, mul_add]⟩

theorem Rep.change (hf : Rep ρ x d F) (hρ : 0 < ρ)
    (hg : HahnSeries.ofPowerSeries ℤ L G = HahnSeries.single (e : ℤ) 1 * x) :
    Rep ρ x e G := by
  have h := (restricted_X_pow ρ e).mul hf.restricted
  rw [hf.cross hg] at h
  have ht := ((Bound.of_restricted hρ h).tail d).restricted
  rw [high_shift] at ht
  exact ⟨ht,hg⟩

variable [CompleteSpace L]

theorem HasValue.value (h : HasValue ρ z x a) (hz : z ≠ 0) (hzρ : ‖z‖ ≤ ρ)
    (hg : Rep ρ x e G) : diskValue G z = z ^ e * a := by
  obtain ⟨d,F,hf,he⟩ := h
  have hcross := congrArg (fun H => diskValue H z) (hf.cross hg.eq)
  rw [diskValue_mul (restricted_X_pow ρ e) hf.restricted hzρ,
    diskValue_mul (restricted_X_pow ρ d) hg.restricted hzρ, value_X_pow, value_X_pow,
    he, mul_left_comm] at hcross
  exact mul_left_cancel₀ (pow_ne_zero d hz) hcross.symm

theorem HasValue.add (hf : HasValue ρ z x a) (hg : HasValue ρ z y b) (hz : ‖z‖ ≤ ρ) :
    HasValue ρ z (x+y) (a+b) := by
  obtain ⟨d,F,hF,hf'⟩ := hf
  obtain ⟨e,G,hG,hg'⟩ := hg
  have h := hF.shift e
  rw [Nat.add_comm e d] at h
  refine ⟨d+e,_,h.add (hG.shift d),?_⟩
  rw [diskValue_add h.restricted (hG.shift d).restricted hz,
    diskValue_mul (restricted_X_pow ρ e) hF.restricted hz,
    diskValue_mul (restricted_X_pow ρ d) hG.restricted hz, value_X_pow, value_X_pow,
    hf',hg',pow_add]
  ring

theorem HasValue.mul (hf : HasValue ρ z x a) (hg : HasValue ρ z y b) (hz : ‖z‖ ≤ ρ) :
    HasValue ρ z (x*y) (a*b) := by
  obtain ⟨d,F,hF,hf'⟩ := hf
  obtain ⟨e,G,hG,hg'⟩ := hg
  refine ⟨d+e,_,hF.mul hG,?_⟩
  rw [diskValue_mul hF.restricted hG.restricted hz, hf', hg', pow_add, mul_mul_mul_comm]

theorem LaurentOrder.mul (hf : LaurentOrder ρ z x m) (hg : LaurentOrder ρ z y n)
    (hz : ‖z‖ ≤ ρ) : LaurentOrder ρ z (x*y) (m+n) := by
  obtain ⟨d,F,hF,hf'⟩ := hf
  obtain ⟨e,G,hG,hg'⟩ := hg
  exact ⟨d+e,_,hF.mul hG,order_mul hz hf' hg'⟩

theorem LaurentOrder.ne_zero (h : LaurentOrder ρ z x m) (hz : ‖z‖ ≤ ρ) : x ≠ 0 := by
  obtain ⟨d,F,hF,hf⟩ := h
  intro hx
  have h0 : F = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    (by rw [hF.eq, hx, mul_zero, map_zero])
  exact (Nat.not_succ_le_self m) (hf.le (n := m+1) hz (isRestricted_zero ρ)
    (by rw [h0,mul_zero]))

/-- The exact order transfers to any other clearing, even if its
restrictedness has not been supplied separately. -/
theorem LaurentOrder.hasOrder (h : LaurentOrder ρ z x m) (hz : z ≠ 0) (hzρ : ‖z‖ < ρ)
    (hg : HahnSeries.ofPowerSeries ℤ L G = HahnSeries.single (e : ℤ) 1 * x) :
    HasOrder ρ G z m := by
  obtain ⟨d,F,hF,hf⟩ := h
  have hG := hF.change ((norm_nonneg z).trans_lt hzρ) hg
  have hp (i : ℕ) : diskValue (X ^ i) z ≠ 0 := (value_X_pow z i).trans_ne (pow_ne_zero _ hz)
  apply order_cancel hzρ hG.restricted (restricted_X_pow ρ d) (hp d)
  rw [mul_comm, ← hF.cross hg, mul_comm]
  exact order_mul hzρ.le hf (order_zero (restricted_X_pow ρ e) (hp e))

theorem LaurentOrder.cancel (h : LaurentOrder ρ z (x*y) m) (hz : z ≠ 0) (hzρ : ‖z‖ < ρ)
    (hf : HasValue ρ z x a) (hg : HasValue ρ z y b) (hb : b ≠ 0) :
    LaurentOrder ρ z x m := by
  obtain ⟨d,F,hF,_⟩ := hf
  obtain ⟨e,G,hG,hg'⟩ := hg
  exact ⟨d,F,hF,order_cancel hzρ hF.restricted hG.restricted
    (hg'.trans_ne (mul_ne_zero (pow_ne_zero e hz) hb)) (h.hasOrder hz hzρ (hF.mul hG).eq)⟩

end DiskOrder

end
end DiskOrderLaurent

section DiskOrderPolynomial

/-!
A simple root remains simple on composition with an expansion for which
the difference from its value has order one.
-/

noncomputable section
open Polynomial DiskDivision
open scoped LaurentSeries

namespace DiskOrder

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    {ρ : ℝ} {z a : L} {x : L⸨X⸩}

theorem HasValue.eval₂ (hx : HasValue ρ z x a) (hz : ‖z‖ ≤ ρ) (Q : L[X]) :
    HasValue ρ z (Q.eval₂ HahnSeries.C x) (Q.eval a) := by
  induction Q using Polynomial.induction_on with
  | C r =>
    rw [Polynomial.eval₂_C,eval_C]
    exact HasValue.const ρ z r
  | add P Q hp hq =>
    rw [Polynomial.eval₂_add,eval_add]
    exact hp.add hq hz
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.eval₂_mul,eval_mul,Polynomial.eval₂_X,eval_X]
    exact ih.mul hx hz

theorem simple_composition (hz : z ≠ 0) (hzρ : ‖z‖ ≤ ρ) (hx : HasValue ρ z x a)
    (ho : LaurentOrder ρ z (x - HahnSeries.C a) 1)
    {Q : L[X]} (hq : Q.eval a = 0) (hd : Q.derivative.eval a ≠ 0) :
    LaurentOrder ρ z (Q.eval₂ HahnSeries.C x) 1 := by
  obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot a from hq)
  have hg : G.eval a ≠ 0 := by
    simpa only [hG, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] using hd
  rw [hG,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C]
  exact ho.mul ((hx.eval₂ hzρ G).order_zero hz hg) hzρ

/-- Use a rational polynomial so its composition is an element of the original ring. -/
theorem simple_minpoly [Algebra ℚ L] {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* L⸨X⸩) {t : A} (hz : z ≠ 0) (hzρ : ‖z‖ ≤ ρ)
    (hx : HasValue ρ z (φ t) a) (ho : LaurentOrder ρ z (φ t - HahnSeries.C a) 1)
    (hi : IsIntegral ℚ a) : LaurentOrder ρ z (φ (aeval t (minpoly ℚ a))) 1 := by
  let P := minpoly ℚ a
  let Q := P.map (algebraMap ℚ L)
  have hr : aeval a P = 0 := minpoly.aeval ℚ a
  have hs : P.Separable := (minpoly.irreducible hi).separable
  have hq : Q.eval a = 0 := by
    rw [show Q = P.map (algebraMap ℚ L) from rfl, eval_map]
    exact hr
  have hd : Q.derivative.eval a ≠ 0 := by
    rw [show Q = P.map (algebraMap ℚ L) from rfl, derivative_map, eval_map]
    exact hs.aeval_derivative_ne_zero hr
  have he : φ (aeval t P) = Q.eval₂ HahnSeries.C (φ t) := by
    have eq : φ.comp (algebraMap ℚ A) = (HahnSeries.C : L →+* L⸨X⸩).comp (algebraMap ℚ L) :=
      Subsingleton.elim _ _
    unfold Q
    rw [aeval_def, hom_eval₂, eval₂_map, eq]
  rw [show minpoly ℚ a = P from rfl, he]
  exact simple_composition hz hzρ hx ho hq hd

end DiskOrder

end
end DiskOrderPolynomial

section DiskOrderPlace

/-!
Two facts about an affine point. M030 gives a global function of order one.
M014 identifies the valuation ring with the localization, so fractions of
order zero can be cleared using a denominator of order zero.
-/

noncomputable section
open Curve FunctionField

namespace DiskOrder

private theorem integral_of_kernel {A L : Type*} [CommRing A] [Algebra ℚ A]
    [IsDedekindDomain A] [Algebra.FiniteType ℚ A] [Field L] [Algebra ℚ L]
    (ev : A →ₐ[ℚ] L) (hne : RingHom.ker ev ≠ ⊥) (a : A) : IsIntegral ℚ (ev a) := by
  let M := RingHom.ker ev
  have hprime : M.IsPrime := RingHom.ker_isPrime ev
  have : M.IsMaximal := hprime.isMaximal hne
  letI : Algebra ℚ (A ⧸ M) := inferInstance
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  exact (IsIntegral.of_finite ℚ (Ideal.Quotient.mk M a)).map (Ideal.kerLiftAlg ev)

variable {K L : Type*} [Field K] [Algebra ℚ K] [IsFunctionField ℚ K]
    [Field L] [Algebra ℚ L] {o P : Place ℚ K}
    (hP : P ≠ o) (ev : o.affineRing →ₐ[ℚ] L)
    (hk : ∀ a : o.affineRing, ev a = 0 ↔ P.1 (a : K) < 1)

include hP hk in
theorem integral_value [IsDedekindDomain o.affineRing] [Algebra.FiniteType ℚ o.affineRing]
    (a : o.affineRing) : IsIntegral ℚ (ev a) := by
  let M := RingHom.ker ev
  have hne : M ≠ ⊥ := by
    obtain ⟨u,hu,ho⟩ := Place.exists_mem_affineRing_ord_eq_one hP
    have hm : (⟨u,hu⟩ : o.affineRing) ∈ M :=
      (hk _).mpr (P.valuation_lt_one_of_ord_pos (by change 0 < P.ord u; rw [ho]; decide))
    intro he
    rw [he,Ideal.mem_bot] at hm
    have hz : u = 0 := congrArg Subtype.val hm
    simp [hz] at ho
  exact integral_of_kernel ev hne a

include hP hk in
theorem unit_presentation [IsFractionRing o.affineRing K] [IsDedekindDomain o.affineRing]
    {f u : o.affineRing} (hf : (f : K) ≠ 0) (hu : P.ord (u : K) = 1) :
    ∃ s b : o.affineRing, ev s ≠ 0 ∧ ev b ≠ 0 ∧
      f * s = u ^ (P.ord (f : K)).toNat * b := by
  let m := (P.ord (f : K)).toNat
  have hf₀ : 0 ≤ P.ord (f : K) := P.valuation_le_one_iff.mp (f.property P hP)
  have hm : (m : ℤ) = P.ord (f : K) := Int.toNat_of_nonneg hf₀
  have hn : (u : K) ^ m ≠ 0 := pow_ne_zero _ (Valuation.ne_zero_of_ord_eq_one hu)
  let w := (f : K) / (u : K) ^ m
  have hw : P.1 w = 1 := by
    apply (P.1.ord_eq_zero_iff (div_ne_zero hf hn)).mp
    rw [P.1.ord_div hf hn, P.1.ord_pow, hm, show P.1.ord (u : K) = 1 from hu, mul_one]
    exact sub_self _
  have : IsIntegrallyClosedIn o.affineRing K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  have hsub : (o.affineRing : Set K) ⊆ P.ring := fun _ ha => ha P hP
  have hloc : w ∈ localAt o.affineRing P.ring := by
    change w ∈ (localAt o.affineRing P.ring : Set K)
    rw [Curve.coe_localAt_eq le_rfl hsub]
    exact P.mem_ring_iff.mpr hw.le
  obtain ⟨s,hs,hs₁,hb⟩ := mem_localAt.mp hloc
  have hs' : P.1 s = 1 := (hs P hP).eq_or_lt.elim id fun h =>
    False.elim (((P.valuation_ring_lt_one_iff).mpr h).ne hs₁)
  refine ⟨⟨s,hs⟩,⟨s*w,hb⟩,?_,?_,?_⟩
  · exact fun h => ((hk _).mp h).ne hs'
  · exact fun h => ((hk _).mp h).ne (show P.1 (s*w) = 1 by rw [map_mul,hs',hw,one_mul])
  · apply Subtype.ext
    change (f : K) * s = (u : K) ^ m * (s * ((f : K) / (u : K) ^ m))
    rw [mul_left_comm, mul_div_cancel₀ _ hn, mul_comm]

end DiskOrder

end
end DiskOrderPlace

section DiskOrderTransfer

/-!
At a point of the affine curve an analytic uniformizer is an algebraic
uniformizer. Comparing the two orders then only requires clearing a
unit fraction in the local ring.
-/

noncomputable section
open Curve DiskDivision PowerSeries
open scoped LaurentSeries

namespace DiskOrder

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    {ρ : ℝ} {z : L} {x y : L⸨X⸩}

theorem LaurentOrder.pow_of_one (h : LaurentOrder ρ z x 1) (hz : z ≠ 0)
    (hzρ : ‖z‖ ≤ ρ) (n : ℕ) : LaurentOrder ρ z (x ^ n) n := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa only [map_one] using (HasValue.const ρ z 1).order_zero hz one_ne_zero
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h hzρ

theorem simple_not_product (hz : z ≠ 0) (hzρ : ‖z‖ < ρ)
    (hf : HasValue ρ z x 0) (hg : HasValue ρ z y 0)
    (ho : LaurentOrder ρ z (x*y) 1) : False := by
  obtain ⟨d,F,hF,he⟩ := hf
  obtain ⟨e,G,hG,he'⟩ := hg
  rw [mul_zero] at he he'
  obtain ⟨Q,hQ,hq⟩ := divide_zero hzρ hF.restricted he
  obtain ⟨U,hU,hu⟩ := divide_zero hzρ hG.restricted he'
  have h := ho.hasOrder hz hzρ (hF.mul hG).eq
  have hdiv : F*G = (X - C z)^2 * (Q*U) := by rw [hq,hu,sq,mul_mul_mul_comm]
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (h.le hzρ.le (hQ.mul hU) hdiv)

variable {K : Type*} [Field K] [Algebra ℚ K] [IsFunctionField ℚ K]
    [Algebra ℚ L] {o P : Place ℚ K}
    [IsFractionRing o.affineRing K] [IsDedekindDomain o.affineRing]
    (hP : P ≠ o) (ev : o.affineRing →ₐ[ℚ] L) (φ : o.affineRing →+* L⸨X⸩)
    (hk : ∀ a : o.affineRing, ev a = 0 ↔ P.1 (a : K) < 1)
    (hv : ∀ a : o.affineRing, HasValue ρ z (φ a) (ev a))
    (hz : z ≠ 0) (hzρ : ‖z‖ < ρ)

include hP hk hv hz hzρ

theorem algebraic_order_one {g : o.affineRing} (hg : ev g = 0)
    (ho : LaurentOrder ρ z (φ g) 1) : P.ord (g : K) = 1 := by
  have hg₀ : (g : K) ≠ 0 := by
    intro h
    exact ho.ne_zero hzρ.le (by rw [show g = 0 from Subtype.ext h,map_zero])
  have hp : 0 < P.ord (g : K) := (P.valuation_lt_one_iff hg₀).mp ((hk g).mp hg)
  by_contra hne
  obtain ⟨a,ha,ha₁⟩ := Place.exists_mem_affineRing_ord_eq_one hP
  let u : o.affineRing := ⟨a,ha⟩
  have hu : ev u = 0 := (hk u).mpr (P.valuation_lt_one_of_ord_pos (by
    change 0 < P.ord a
    rw [ha₁]
    decide))
  obtain ⟨s,b,hs,_,he⟩ := unit_presentation hP ev hk (u := u) hg₀ ha₁
  obtain ⟨k,hk'⟩ : ∃ k : ℕ, (P.ord (g : K)).toNat = k + 1 + 1 :=
    ⟨(P.ord (g : K)).toNat - 2,by omega⟩
  let v := u ^ (k+1) * b
  have he' : g * s = u * v := by
    rw [he,hk',pow_succ' u (k+1),mul_assoc]
  have hv₀ : ev v = 0 := by
    unfold v
    rw [map_mul, map_pow, hu, zero_pow (Nat.succ_ne_zero k), zero_mul]
  have hprod : LaurentOrder ρ z (φ u * φ v) 1 := by
    rw [← map_mul, ← he', map_mul]
    exact ho.mul ((hv s).order_zero hz hs) hzρ.le
  exact simple_not_product hz hzρ (hu ▸ hv u) (hv₀ ▸ hv v) hprod

theorem transfer {g : o.affineRing} (hg : ev g = 0) (ho : LaurentOrder ρ z (φ g) 1)
    {f : o.affineRing} (hf : f ≠ 0) :
    LaurentOrder ρ z (φ f) (P.ord (f : K)).toNat := by
  have hg₁ := algebraic_order_one hP ev φ hk hv hz hzρ hg ho
  have hf₀ : (f : K) ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨s,b,hs,hb,he⟩ := unit_presentation hP ev hk hf₀ hg₁
  refine LaurentOrder.cancel ?_ hz hzρ (hv f) (hv s) hs
  rw [← map_mul,he,map_mul,map_pow]
  exact (ho.pow_of_one hz hzρ.le _).mul ((hv b).order_zero hz hb) hzρ.le

end DiskOrder

end
end DiskOrderTransfer

section DiskOrderCore

/-!
The order of a zero of the Laurent expansion agrees with the order at
the corresponding place. The evaluation map is used only through its
kernel and its compatibility with a single clearing of each element.
-/

noncomputable section
open Curve CuspField PrincipalPart DiskDivision PowerSeries
open scoped LaurentSeries

namespace DiskOrder

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [Algebra ℚ L]
    {ρ : ℝ} {z a : L} {d : ℕ}

theorem pole_difference {t : ℚ⸨X⸩} (ht : IntegralPole t d)
    (hd : 0 < d) (hu : ‖(d : L)‖ = 1) (hz : z ≠ 0) (hzρ : ‖z‖ < ρ) (hρ : ρ < 1)
    (hv : HasValue ρ z (LaurentSeries.mapRingHom (algebraMap ℚ L) t) a) :
    LaurentOrder ρ z (LaurentSeries.mapRingHom (algebraMap ℚ L) t - HahnSeries.C a) 1 := by
  let W := LaurentSeries.mapRingHom (algebraMap ℚ L) t
  let F := W.powerSeriesPart
  have hW : W.order = -(d : ℤ) :=
    (LaurentSeries.order_mapRingHom (algebraMap ℚ L).injective t).trans ht.order_eq
  have hc (i : ℕ) : coeff i F = algebraMap ℚ L (t.coeff (-(d : ℤ) + i)) := by
    unfold F
    rw [LaurentSeries.powerSeriesPart_coeff,hW]
    rfl
  have h0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc, Nat.cast_zero, add_zero, ht.leading, map_one]
  have hf : Bound ρ F 1 := by
    apply Bound.of_bounded ((norm_nonneg z).trans_lt hzρ) hρ
    intro i
    rw [hc]
    obtain ⟨n,hn⟩ := Subring.mem_bot.mp (ht.integral (-(d : ℤ) + i))
    rw [← hn, map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one L n
  have hrep : Rep ρ W d F := by
    refine ⟨hf.restricted,?_⟩
    unfold F
    rw [LaurentSeries.ofPowerSeries_powerSeriesPart,hW,neg_neg]
  refine ⟨d,F - X^d * C a,⟨hf.restricted.sub ((restricted_X_pow ρ d).mul (isRestricted_C ρ a)),
    ?_⟩,simple_zero hzρ hf h0 hd hu (hv.value hz hzρ.le hrep)⟩
  change HahnSeries.ofPowerSeries ℤ L (F - X^d * C a) = HahnSeries.single (d : ℤ) 1 *
    (W - HahnSeries.C a)
  rw [map_sub,map_mul,HahnSeries.ofPowerSeries_X_pow,HahnSeries.ofPowerSeries_C,hrep.eq,mul_sub]

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
    (D : Model p K) (r : Relation p D.x D.y)

/-- Rational expansion followed by the chosen extension of the coefficients. -/
def expansion (L : Type*) [NormedField L] [Algebra ℚ L] : D.o.affineRing →+* L⸨X⸩ :=
  (LaurentSeries.mapRingHom (algebraMap ℚ L)).comp (D.e.comp D.o.affineRing.val).toRingHom

include r in
theorem hasOrder {P : Place ℚ K} (hP : P ≠ D.o)
    (ev : D.o.affineRing →ₐ[ℚ] L)
    (hk : ∀ a : D.o.affineRing, ev a = 0 ↔ P.1 (a : K) < 1)
    (hz : z ≠ 0) (hzρ : ‖z‖ < ρ) (hρ : ρ < 1)
    (hv : ∀ a : D.o.affineRing, HasValue ρ z (expansion D L a) (ev a))
    {f : D.o.affineRing} (hf : f ≠ 0) {F : PowerSeries L}
    (he : HahnSeries.ofPowerSeries ℤ L F = HahnSeries.single (d : ℤ) 1 * expansion D L f) :
    HasOrder ρ F z (P.ord (f : K)).toNat := by
  have := D.functionField r
  obtain ⟨hfrac,hded,hfin⟩ := D.affine_structure r
  obtain ⟨n,hn,hu⟩ := exists_unit_degree L (p ^ 2)
  obtain ⟨b,hb,_,ht⟩ := D.monic_section r hn
  let t : D.o.affineRing := ⟨b,(D.mem_V.mp hb).1⟩
  have hpos : 0 < n := (pow_pos (NeZero.pos p) 2).trans_le hn
  have ho : LaurentOrder ρ z (expansion D L t - HahnSeries.C (ev t)) 1 :=
    pole_difference ht hpos hu hz hzρ hρ (hv t)
  have hi := integral_value hP ev hk t
  have hg := simple_minpoly (expansion D L) hz hzρ.le (hv t) ho hi
  have hzero : ev (Polynomial.aeval t (minpoly ℚ (ev t))) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, minpoly.aeval]
  exact (transfer hP ev (expansion D L) hk hv hz hzρ hzero hg hf).hasOrder hz hzρ he

end DiskOrder

end
end DiskOrderCore

section DiskOrder

/-!
Public interface for a clearing operation such as CuspEval.clearRat.
The radius may equal the norm of the point. For the zero function there
is no finite analytic order.
-/

noncomputable section
open Curve CuspField PrincipalPart DiskDivision PowerSeries
open scoped LaurentSeries

namespace DiskOrder

variable {K L : Type*} [Field K] [Algebra ℚ K] [NormedField L]
    [IsUltrametricDist L] [CompleteSpace L] [Algebra ℚ L] {p : ℕ} [NeZero p]
    (D : Model p K) (r : Relation p D.x D.y) {P : Place ℚ K} (hP : P ≠ D.o)
    {z : L} (ev : D.o.affineRing →ₐ[ℚ] L)
    (hk : ∀ a : D.o.affineRing, ev a = 0 ↔ P.1 (a : K) < 1)
    (clear : ℕ → ℚ⸨X⸩ → PowerSeries L)
    (he : ∀ {x : ℚ⸨X⸩} {d : ℕ}, PoleLE x d →
      HahnSeries.ofPowerSeries ℤ L (clear d x) = HahnSeries.single (d : ℤ) 1 *
        LaurentSeries.mapRingHom (algebraMap ℚ L) x)
    (hr : ∀ (a : D.o.affineRing) (d : ℕ) {σ : ℝ}, 0 < σ → σ < 1 →
      IsRestricted σ (clear d (D.e a)))
    (hv : ∀ (a : D.o.affineRing) {d : ℕ}, PoleLE (D.e a) d →
      diskValue (clear d (D.e a)) z = z ^ d * ev a)
    {ρ : ℝ} (hz : z ≠ 0) (hzρ : ‖z‖ ≤ ρ) (hρ : ρ < 1)

include r hP hk he hr hv hz hzρ hρ

/-- Applies directly to any admissible clearing, with no bound on its excess degree. -/
theorem hasOrder_clear {f : D.o.affineRing} (hf : f ≠ 0) {d : ℕ} (hd : PoleLE (D.e f) d) :
    HasOrder ρ (clear d (D.e f)) z (P.ord (f : K)).toNat := by
  obtain ⟨σ,hσ,hσ₁⟩ := exists_between hρ
  have hρ₀ := (norm_pos_iff.mpr hz).trans_le hzρ
  have hread (a : D.o.affineRing) : HasValue σ z (expansion D L a) (ev a) := by
    obtain ⟨i,hi⟩ := D.affine_iff.mp a.property
    have ha := (D.mem_V.mp hi).2
    exact ⟨i,clear i (D.e a),⟨hr a i (hρ₀.trans hσ) hσ₁,he ha⟩,hv a ha⟩
  exact restrict_order hρ₀.le hσ.le
    (hasOrder D r hP ev hk hz (hzρ.trans_lt hσ) hσ₁ hread hf (d := d) (he hd))

/-- Identification of the integer order, also handling the zero function. -/
theorem hasOrder_clear_iff (f : D.o.affineRing) {d n : ℕ} (hd : PoleLE (D.e f) d) :
    HasOrder ρ (clear d (D.e f)) z n ↔ f ≠ 0 ∧ (n : ℤ) = P.ord (f : K) := by
  have hn : 0 ≤ P.ord (f : K) := P.valuation_le_one_iff.mp (f.property P hP)
  have h (hf : f ≠ 0) := hasOrder_clear D r hP ev hk clear he hr hv hz hzρ hρ hf hd
  constructor
  · intro ho
    have hf : f ≠ 0 := by
      intro hzero
      have hl : LaurentOrder ρ z (expansion D L f) n :=
        ⟨d,_,⟨hr f d ((norm_pos_iff.mpr hz).trans_le hzρ) hρ,he hd⟩,ho⟩
      exact hl.ne_zero hzρ (by rw [hzero,map_zero])
    exact ⟨hf,by rw [ho.unique (h hf) hzρ,Int.toNat_of_nonneg hn]⟩
  · rintro ⟨hf,heq⟩
    simpa only [← heq,Int.toNat_natCast] using h hf

end DiskOrder

end
end DiskOrder
