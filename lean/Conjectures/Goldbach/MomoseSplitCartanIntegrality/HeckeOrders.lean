import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalOrders
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalCounts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PlaceFibres
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation
import Conjectures.Erdos.MerelAllDimensions.M032
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeOrders in the Goldbach archive (Apache-2.0).

section DiskOrderHeckePoint

/-!
Local order on a punctured open disk. Different representatives and
different radii may be used for every factor of a finite product.
-/

noncomputable section
open DiskDivision PowerSeries
open scoped LaurentSeries

namespace DiskOrder

variable {L : Type*} [NormedField L] {ρ σ : ℝ} {z : L}
    {x y : L⸨X⸩} {m n : ℕ} {F : PowerSeries L}

/-- Exact order on some strictly larger closed disk of radius less than one. -/
def PointOrder (z : L) (x : L⸨X⸩) (m : ℕ) : Prop :=
  ∃ ρ : ℝ, ‖z‖ < ρ ∧ ρ < 1 ∧ LaurentOrder ρ z x m

theorem shrink_restricted (hF : IsRestricted ρ F) (hσ : 0 ≤ σ) (h : σ ≤ ρ) :
    IsRestricted σ F := by
  apply (isRestricted_iff' σ F).mpr
  exact squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hσ i))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ h i) (norm_nonneg _))
    ((isRestricted_iff' ρ F).mp hF)

theorem LaurentOrder.shrink (ho : LaurentOrder ρ z x m) (hσ : 0 ≤ σ) (h : σ ≤ ρ) :
    LaurentOrder σ z x m := by
  obtain ⟨d,F,hF,hm⟩ := ho
  exact ⟨d,F,⟨shrink_restricted hF.restricted hσ h,hF.eq⟩,restrict_order hσ h hm⟩

variable [IsUltrametricDist L] [CompleteSpace L]

namespace PointOrder

theorem unique (h : PointOrder z x m) (h' : PointOrder z x n) (hz : z ≠ 0) : m = n := by
  obtain ⟨ρ,hr,_,hm⟩ := h
  obtain ⟨σ,hs,_,hn⟩ := h'
  have hz' := lt_min hr hs
  have h₀ := (norm_nonneg z).trans hz'.le
  obtain ⟨d,F,hF,hf⟩ := hm.shrink h₀ (min_le_left ρ σ)
  exact hf.unique ((hn.shrink h₀ (min_le_right ρ σ)).hasOrder hz hz' hF.eq) hz'.le

theorem mul (h : PointOrder z x m) (h' : PointOrder z y n) :
    PointOrder z (x*y) (m+n) := by
  obtain ⟨ρ,hr,hr',hm⟩ := h
  obtain ⟨σ,hs,_,hn⟩ := h'
  have hz := lt_min hr hs
  have h₀ := (norm_nonneg z).trans hz.le
  exact ⟨min ρ σ,hz,(min_le_left _ _).trans_lt hr',
    (hm.shrink h₀ (min_le_left _ _)).mul (hn.shrink h₀ (min_le_right _ _)) hz.le⟩

theorem prod {ι : Type*} (s : Finset ι) (f : ι → L⸨X⸩) (a : ι → ℕ)
    (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) (h : ∀ i ∈ s, PointOrder z (f i) (a i)) :
    PointOrder z (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    obtain ⟨ρ,hρ,hρ₁⟩ := exists_between hz₁
    refine ⟨ρ,hρ,hρ₁,?_⟩
    simpa only [map_one] using (HasValue.const ρ z 1).order_zero hz one_ne_zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A second factor regular at a punctured disk point may only increase the order. -/
theorem le_of_mul (hx : PointOrder z x m) (hxy : PointOrder z (x*y) n) (hz : z ≠ 0)
    (hy : ∀ r : ℝ, ‖z‖ < r → r < 1 → ∃ d G, Rep r y d G) : m ≤ n := by
  obtain ⟨ρ,hr,hr',hm⟩ := hx
  obtain ⟨σ,hs,_,hn⟩ := hxy
  have hz' := lt_min hr hs
  have h₀ := (norm_nonneg z).trans hz'.le
  obtain ⟨d,F,hF,hf⟩ := hm.shrink h₀ (min_le_left ρ σ)
  obtain ⟨e,G,hG⟩ := hy _ hz' ((min_le_left _ _).trans_lt hr')
  have ho := (hn.shrink h₀ (min_le_right ρ σ)).hasOrder hz hz' (hF.mul hG).eq
  obtain ⟨H,hH,_,he⟩ := hf
  exact ho.le hz'.le (hH.mul hG.restricted) (by rw [he, mul_assoc])

end PointOrder

/-- Pulling a product of m copies of a simple zero gives exact order m. -/
theorem order_pow_simple (hz : ‖z‖ ≤ ρ) (h : HasOrder ρ F z 1) (m : ℕ) :
    HasOrder ρ (F^m) z m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact order_zero (isRestricted_one ρ) ((diskValue_one z).trans_ne one_ne_zero)
  | succ m ih =>
    rw [pow_succ]
    exact order_mul hz ih h

end DiskOrder

end
end DiskOrderHeckePoint

section DiskOrderSites

/-! Analytic orders as coefficients of localized affine zero divisors. -/

open Curve ColemanLog CuspField CuspEval DiskOrder
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

theorem has_value {z : Disk ℓ} (hz : z.val ≠ 0)
    (f : D.o.affineRing) {ρ : ℝ} (hρ : 0 < ρ) (h₁ : ρ < 1) :
    HasValue ρ z.val (extend ℓ (D.e f.val)) (D.evalAffine r hz z.property f) := by
  obtain ⟨n,hp⟩ := exists_pole (D.e f.val)
  exact ⟨n,clearRat ℓ n (D.e f.val),⟨D.restricted_clearAffine r ℓ f n hρ h₁,
    coe_clearRat ℓ hp⟩,D.diskValue_evalAffine r hz z.property f hp⟩

theorem at_regular {z : Disk ℓ} (hz : z.val ≠ 0) {Q : Place ℚ K}
    (hQ : located D r Q z) {f : D.o.affineRing} (hf : f ≠ 0)
    {ρ : ℝ} (hρ : ‖z.val‖ ≤ ρ) (h₁ : ρ < 1) {d : ℕ} (hd : PrincipalPart.PoleLE (D.e f.val) d) :
    DiskDivision.HasOrder ρ (clearRat ℓ d (D.e f.val)) z.val (Q.ord f.val).toNat := by
  obtain ⟨hne,_,hk⟩ := located_regular D r hQ hz
  exact hasOrder_clear D r hne (D.evalAffine r hz z.property) hk (clearRat ℓ)
    (fun h => coe_clearRat ℓ h) (D.restricted_clearAffine r ℓ)
    (fun a {_} h => D.diskValue_evalAffine r hz z.property a h) hz hρ h₁ hf hd

theorem order_localized (n : ℤ) {f : D.o.affineRing} (hf : f ≠ 0)
    (z : Disk ℓ) (hz : z.val ≠ 0) :
    PointOrder z.val (extend ℓ (D.e f.val))
      (((fibres D r ℓ).localize 1 (div ℚ f.val + Finsupp.single D.o n)) z).toNat := by
  haveI := D.functionField r
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between z.property
  have h₀ := (norm_nonneg _).trans_lt hρ
  refine ⟨ρ,hρ,hρ',?_⟩
  by_cases hs : ∃ Q, located D r Q z
  · obtain ⟨Q,hQ⟩ := hs
    obtain ⟨d,hd⟩ := exists_pole (D.e f.val)
    rw [Fibres.localize_at _ _ ((mem_fibres D r).mpr hQ),Finsupp.add_apply,
      Finsupp.single_eq_of_ne (located_regular D r hQ hz).1,add_zero,Curve.div_apply]
    exact ⟨d,_,⟨D.restricted_clearAffine r ℓ f d h₀ hρ',coe_clearRat ℓ hd⟩,
      at_regular D r hz hQ hf hρ.le hρ' hd⟩
  have hv : D.evalAffine r hz z.property f ≠ 0 :=
    fun h => hs (located_of_zero D r hz hf h)
  have hnone : ∀ Q, z ∉ (fibres D r ℓ).restrict 1 Q := by
    rw [Fibres.restrict_one]
    exact fun Q h => hs ⟨Q,(mem_fibres D r).mp h⟩
  rw [Fibres.localize_vanish _ _ hnone,Int.toNat_zero]
  exact (has_value D r hz f h₀ hρ').order_zero hz hv

def orderAt (d : ColemanLog.Divisor ℓ) (x : ℂ_[ℓ]) : ℕ :=
  if h : ‖x‖ < 1 then (d ⟨x,h⟩).toNat else 0

theorem orderAt_val (d : ColemanLog.Divisor ℓ) (z : Disk ℓ) :
    orderAt d z.val = (d z).toNat := by rw [orderAt,dif_pos z.property]

theorem orderAt_cast {d : ColemanLog.Divisor ℓ} (hd : 0 ≤ d) (z : Disk ℓ) :
    (orderAt d z.val : ℤ) = d z := by
  rw [orderAt_val,Int.toNat_of_nonneg (hd z)]

theorem all_orders (n : ℤ) {f : D.o.affineRing} (hf : f ≠ 0) :
    ∀ z : ℂ_[ℓ], z ≠ 0 → ‖z‖ < 1 →
      PointOrder z (extend ℓ (D.e f.val))
        (orderAt ((fibres D r ℓ).localize 1 (div ℚ f.val + Finsupp.single D.o n)) z) := by
  intro z hz hz'
  rw [orderAt,dif_pos hz']
  exact order_localized D r n hf ⟨z,hz'⟩ hz

end CuspZeros

end
end DiskOrderSites

section DiskOrderHeckePower

/-!
A power substitution preserves the order at every nonzero point in
characteristic zero, even when the residue characteristic divides q.
-/

noncomputable section
open DiskDivision PowerSeries Filter
open scoped LaurentSeries Topology

namespace DiskOrder

variable {L : Type*} [NormedField L] {ρ σ : ℝ} {z : L}
    {x : L⸨X⸩} {d m : ℕ} {F : PowerSeries L}
    (q : ℕ) [NeZero q]

theorem restricted_expand (hσ : 0 ≤ σ) (h : σ ^ q ≤ ρ) (hF : IsRestricted ρ F) :
    IsRestricted σ (expand q (NeZero.ne q) F) := by
  have h' := shrink_restricted hF (pow_nonneg hσ q) h
  have ht := ((isRestricted_iff' _ F).mp h').comp (Nat.tendsto_div_const_atTop (NeZero.ne q))
  apply (isRestricted_iff' σ _).mpr
  refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hσ i)) ?_ ht
  intro i
  change ‖coeff i (expand q (NeZero.ne q) F)‖ * σ ^ i ≤ ‖coeff (i/q) F‖ * (σ ^ q) ^ (i/q)
  rw [coeff_expand]
  split_ifs with hi
  · rw [← pow_mul, Nat.mul_div_cancel' hi]
  · rw [norm_zero,zero_mul]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (pow_nonneg hσ _) _)

theorem Rep.expand (hf : Rep ρ x d F) (hσ : 0 ≤ σ) (h : σ ^ q ≤ ρ) :
    Rep σ (LaurentSeries.substXPow q x) (q*d) (PowerSeries.expand q (NeZero.ne q) F) := by
  refine ⟨restricted_expand q hσ h hf.restricted,?_⟩
  have he : (F : L⸨X⸩) = ((X^d : PowerSeries L) : L⸨X⸩) * x := by
    change HahnSeries.ofPowerSeries ℤ L F = HahnSeries.ofPowerSeries ℤ L (X^d) * x
    rw [HahnSeries.ofPowerSeries_X_pow,hf.eq]
  have he' := congrArg (LaurentSeries.substXPow q) he
  rw [map_mul, LaurentSeries.substXPow_coe, LaurentSeries.substXPow_coe, map_pow, expand_X,
    ← pow_mul, HahnSeries.ofPowerSeries_X_pow] at he'
  exact he'

private theorem exists_radius (hz₁ : ‖z‖ < 1) (hr : ‖z ^ q‖ < ρ) :
    ∃ s : ℝ, ‖z‖ < s ∧ s < 1 ∧ s ^ q < ρ := by
  rw [norm_pow] at hr
  have ht : Tendsto (fun s : ℝ => s ^ q) (𝓝[>] ‖z‖) (𝓝 (‖z‖ ^ q)) :=
    ((tendsto_id (x := 𝓝 ‖z‖)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi ‖z‖))).pow q
  have hu : ∀ᶠ s in 𝓝[>] ‖z‖, s < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz₁)
  suffices h : ∀ᶠ s in 𝓝[>] ‖z‖, ‖z‖ < s ∧ s < 1 ∧ s ^ q < ρ from h.exists
  filter_upwards [self_mem_nhdsWithin,hu,ht.eventually (gt_mem_nhds hr)] with s hs h₁ h₂
  exact ⟨hs,h₁,h₂⟩

variable [CharZero L]

theorem power_simple (σ : ℝ) (hz : z ≠ 0) : HasOrder σ (X ^ q - C (z ^ q)) z 1 := by
  obtain ⟨H,hH,he,hh⟩ := power_difference σ z q
  refine ⟨H,hH,?_,by rw [pow_one,he]⟩
  rw [hh]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)) (pow_ne_zero _ hz)

variable [IsUltrametricDist L] [CompleteSpace L]

theorem order_expand (hz : z ≠ 0) (hzσ : ‖z‖ ≤ σ) (h : σ ^ q ≤ ρ)
    (ho : HasOrder ρ F (z ^ q) m) :
    HasOrder σ (expand q (NeZero.ne q) F) z m := by
  obtain ⟨H,hH,hn,he⟩ := ho
  have hres := restricted_expand q ((norm_nonneg z).trans hzσ) h hH
  have hu : diskValue (expand q (NeZero.ne q) H) z ≠ 0 := by
    rw [CuspEval.diskValue_expand]
    exact hn
  rw [he,map_mul,map_pow,map_sub,expand_X,expand_C]
  exact order_mul hzσ (order_pow_simple hzσ (power_simple q σ hz) m) (order_zero hres hu)

theorem PointOrder.substXPow (hf : PointOrder (z ^ q) x m) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    PointOrder z (LaurentSeries.substXPow q x) m := by
  obtain ⟨ρ,hr,_,d,F,hF,ho⟩ := hf
  obtain ⟨σ,hs,hs₁,hp⟩ := exists_radius q hz₁ hr
  exact ⟨σ,hs,hs₁,q*d,_,hF.expand q ((norm_nonneg z).trans hs.le) hp.le,
    order_expand q hz hs.le hp.le ho⟩

end DiskOrder

end
end DiskOrderHeckePower

section DiskOrderHeckeRotation

/-!
Changing the disk variable by a scalar of norm one preserves local order.
When d poles have been cleared, undo the extra constant u^d.
-/

noncomputable section
open PowerSeries DiskDivision
open scoped LaurentSeries

namespace DiskOrder

variable {L : Type*} [NormedField L] {ρ : ℝ} {z a : L} {u : Lˣ}
    {F : PowerSeries L} {x : L⸨X⸩} {m d : ℕ}

theorem restricted_rescale (ha : ‖a‖ = 1) (hF : IsRestricted ρ F) :
    IsRestricted ρ (rescale a F) := by
  rw [isRestricted_iff']
  simpa only [coeff_rescale,norm_mul,norm_pow,ha,one_pow,one_mul] using
    (isRestricted_iff' ρ F).mp hF

theorem value_rescale (a z : L) (F : PowerSeries L) :
    diskValue (rescale a F) z = diskValue F (a*z) := by
  unfold diskValue
  apply tsum_congr
  intro n
  rw [coeff_rescale,mul_pow]
  ring

private theorem rescale_const (a c : L) : rescale a (C c) = C c := by
  ext n
  rw [coeff_rescale,coeff_C]
  split_ifs with hn
  · simp [hn]
  · rw [mul_zero]

theorem rescale_coe (u : Lˣ) (F : PowerSeries L) :
    LaurentSeries.rescale u (F : L⸨X⸩) = (rescale (u : L) F : L⸨X⸩) := by
  ext i
  change ↑(u ^ i) * (F : L⸨X⸩).coeff i = (rescale (u : L) F : L⸨X⸩).coeff i
  rcases lt_or_ge i 0 with hi | hi
  · rw [PowerSeries.coeff_coe,PowerSeries.coeff_coe,ite_eq_left hi,ite_eq_left hi,mul_zero]
  lift i to ℕ using hi
  rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
    coeff_rescale,zpow_natCast,Units.val_pow_eq_pow_val]

variable [IsUltrametricDist L] [CompleteSpace L]

theorem order_rescale (hu : ‖(u : L)‖ = 1) (hzρ : ‖z‖ ≤ ρ)
    (ho : HasOrder ρ F ((u : L)*z) m) : HasOrder ρ (rescale (u : L) F) z m := by
  obtain ⟨H,hH,hn,he⟩ := ho
  have hU := (isRestricted_C ρ (u : L)).pow m
  refine ⟨C (u : L) ^ m * rescale (u : L) H,hU.mul (restricted_rescale hu hH),?_,?_⟩
  · rw [diskValue_mul hU (restricted_rescale hu hH) hzρ, value_rescale, ← map_pow,
      value_C]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hn
  · rw [he,map_mul,map_pow,map_sub,rescale_X,rescale_const,map_mul,← mul_sub,mul_pow]
    ring

omit [CompleteSpace L] in
theorem Rep.rescale (hf : Rep ρ x d F) (hu : ‖(u : L)‖ = 1) :
    Rep ρ (LaurentSeries.rescale u x) d
      (PowerSeries.rescale (u : L) F * C (((u : L) ^ d)⁻¹)) := by
  refine ⟨(restricted_rescale hu hf.restricted).mul (isRestricted_C ρ _),?_⟩
  have he : (F : L⸨X⸩) = ((X^d : PowerSeries L) : L⸨X⸩) * x := by
    rw [HahnSeries.ofPowerSeries_X_pow,hf.eq]
  have he' := congrArg (LaurentSeries.rescale u) he
  rw [map_mul,rescale_coe,rescale_coe,map_pow,rescale_X,mul_pow,← map_pow] at he'
  change HahnSeries.ofPowerSeries ℤ L (PowerSeries.rescale (u : L) F) =
    HahnSeries.ofPowerSeries ℤ L (C ((u : L)^d) * X^d) * _ at he'
  rw [map_mul,HahnSeries.ofPowerSeries_C,HahnSeries.ofPowerSeries_X_pow] at he'
  rw [map_mul,he',HahnSeries.ofPowerSeries_C]
  calc
    _ = (HahnSeries.C ((u : L)^d) * HahnSeries.C (((u : L)^d)⁻¹)) *
        (HahnSeries.single (d : ℤ) 1 * LaurentSeries.rescale u x) := by
      rw [mul_assoc _ _ (LaurentSeries.rescale u x), mul_right_comm]
    _ = _ := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero d u.ne_zero), map_one, one_mul]

theorem PointOrder.rescale (hf : PointOrder ((u : L)*z) x m) (hu : ‖(u : L)‖ = 1) :
    PointOrder z (LaurentSeries.rescale u x) m := by
  obtain ⟨ρ,hr,hρ,d,F,hF,ho⟩ := hf
  rw [norm_mul,hu,one_mul] at hr
  refine ⟨ρ,hr,hρ,d,_,hF.rescale hu,?_⟩
  exact order_mul hr.le (order_rescale hu hr.le ho)
    (order_zero (isRestricted_C ρ _) ((value_C z _).trans_ne
      (inv_ne_zero (pow_ne_zero d u.ne_zero))))

end DiskOrder

end
end DiskOrderHeckeRotation

section HeckeNormRoots

/-!
One embedding of the algebraic numbers in ℂ_ℓ transports all the labelled
rotations simultaneously. The coefficient identities are formal, even at
the residue characteristic.
-/

noncomputable section

open LaurentSeries

namespace HeckeNorm

private abbrev A := ↥(algebraicClosure ℚ ℂ)

private def inc : A →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom

private def padic (ℓ : ℕ) [Fact ℓ.Prime] : A →+* ℂ_[ℓ] :=
  (IsAlgClosed.lift : A →ₐ[ℚ] ℂ_[ℓ]).toRingHom

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) [NeZero n]

private def phase (b : ZMod n) : Aˣ := by
  have hm : (PhiPrime.ζ n b : ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (NeZero.pos n)
    rw [← Units.val_pow_eq_pow_val, PhiPrime.ζ_pow, Units.val_one]
    exact isIntegral_one
  refine Units.mk0 (⟨(PhiPrime.ζ n b : ℂ), hm⟩ : A) ?_
  intro h
  exact (PhiPrime.ζ n b).ne_zero (congrArg inc h)

private theorem inc_phase (b : ZMod n) :
    Units.map inc.toMonoidHom (phase n b) = PhiPrime.ζ n b :=
  Units.ext rfl

private theorem phase_pow (b : ZMod n) : phase n b ^ n = 1 := by
  apply Units.map_injective (f := inc.toMonoidHom) inc.injective
  rw [map_pow, inc_phase, PhiPrime.ζ_pow, map_one]

/-- The label b = 0 is the identity rotation. -/
def ζ (b : ZMod n) : ℂ_[ℓ]ˣ := Units.map (padic ℓ).toMonoidHom (phase n b)

@[simp] theorem ζ_zero : ζ ℓ n 0 = 1 := by
  have h : phase n 0 = 1 := by
    apply Units.map_injective (f := inc.toMonoidHom) inc.injective
    rw [inc_phase, map_one]
    apply Units.ext
    simp only [PhiPrime.coe_ζ, AddChar.map_zero_eq_one, Units.val_one]
  rw [ζ, h, map_one]

theorem ζ_pow (b : ZMod n) : ζ ℓ n b ^ n = 1 := by
  rw [ζ, ← map_pow, phase_pow, map_one]

theorem coe_ζ_pow (b : ZMod n) : (ζ ℓ n b : ℂ_[ℓ]) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, ζ_pow, Units.val_one]

theorem ζ_injective : Function.Injective (ζ ℓ n) := by
  intro b c he
  unfold ζ at he
  have h := Units.map_injective (f := (padic ℓ).toMonoidHom) (padic ℓ).injective he
  apply PhiPrime.ζ_injective n
  rw [← inc_phase, ← inc_phase, h]

theorem coe_ζ_injective : Function.Injective (fun b => (ζ ℓ n b : ℂ_[ℓ])) :=
  fun _ _ he => ζ_injective ℓ n (Units.ext he)

theorem ζ_eq_one_iff (b : ZMod n) : ζ ℓ n b = 1 ↔ b = 0 := by
  rw [← ζ_zero ℓ n, (ζ_injective ℓ n).eq_iff]

theorem norm_ζ (b : ZMod n) : ‖(ζ ℓ n b : ℂ_[ℓ])‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp
  rw [← norm_pow, coe_ζ_pow, norm_one, one_pow]

theorem roots_param {s : ℂ_[ℓ]} (hs : s ≠ 0) (z : ℂ_[ℓ]) :
    z ^ n = s ^ n ↔ ∃! b : ZMod n, (ζ ℓ n b : ℂ_[ℓ]) * s = z :=
  PhiPrime.roots_param n _ (coe_ζ_injective ℓ n) (coe_ζ_pow ℓ n) hs z

theorem roots_unity (z : ℂ_[ℓ]) :
    z ^ n = 1 ↔ ∃! b : ZMod n, (ζ ℓ n b : ℂ_[ℓ]) = z := by
  simpa only [one_pow, mul_one] using roots_param ℓ n one_ne_zero z

section Change

variable {B : Type*} [Field B] [Algebra ℚ B]

private theorem map_rat (e : A →+* B) (f : ℚ⸨X⸩) :
    LaurentSeries.mapRingHom e (LaurentSeries.mapRingHom (algebraMap ℚ A) f) =
      LaurentSeries.mapRingHom (algebraMap ℚ B) f := by
  ext i
  rw [coeff_mapRingHom, coeff_mapRingHom, coeff_mapRingHom, RingHom.map_rat_algebraMap]

omit [Algebra ℚ B] in
private theorem map_rotation (e : A →+* B) (u : Aˣ) (f : A⸨X⸩) :
    LaurentSeries.mapRingHom e (rescale u f) =
      rescale (Units.map e.toMonoidHom u) (LaurentSeries.mapRingHom e f) := by
  ext i
  change e (↑(u ^ i) * f.coeff i) = ↑((Units.map e.toMonoidHom u) ^ i) * e (f.coeff i)
  rw [map_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀,
    Units.coe_map] <;> rfl

/-- Pull the product down to algebraic coefficients, then map to ℂ_ℓ.
An arbitrary finite set of labels also covers the deleted product. -/
theorem transfer (s : Finset (ZMod n)) (f g h : ℚ⸨X⸩)
    (he : LaurentSeries.mapRingHom (algebraMap ℚ ℂ) h =
      LaurentSeries.mapRingHom (algebraMap ℚ ℂ) f *
        ∏ b ∈ s, rescale (PhiPrime.ζ n b) (LaurentSeries.mapRingHom (algebraMap ℚ ℂ) g)) :
    LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ]) h =
      LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ]) f *
        ∏ b ∈ s, rescale (ζ ℓ n b) (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[ℓ]) g) := by
  have ha : LaurentSeries.mapRingHom (algebraMap ℚ A) h =
      LaurentSeries.mapRingHom (algebraMap ℚ A) f *
        ∏ b ∈ s, rescale (phase n b) (LaurentSeries.mapRingHom (algebraMap ℚ A) g) := by
    apply LaurentSeries.mapRingHom_injective inc.injective
    simpa only [map_mul, map_prod, map_rat, map_rotation, inc_phase] using he
  have hp := congrArg (LaurentSeries.mapRingHom (padic ℓ)) ha
  simpa only [map_mul, map_prod, map_rat, map_rotation, ζ] using hp

end Change
end HeckeNorm

end
end HeckeNormRoots

section DiskOrderHecke

/-!
Pointwise orders under the two norm identities in the punctured disk.
The ordinary branch counts every q-th root once. The deleted branch
only needs regularity of the remaining factors at nonzero points.
-/

noncomputable section
open LaurentSeries CuspEval
open scoped Classical

namespace DiskOrder

variable {ℓ : ℕ} [Fact ℓ.Prime]
    {f₁ f₂ N₁ : ℂ_[ℓ]⸨X⸩} {a : ℂ_[ℓ] → ℕ} {z : ℂ_[ℓ]} {n : ℕ}

/-- Reindex by actual roots, removing the choice of a q-th root of z. -/
theorem sum_rotations (q : ℕ) [NeZero q] {s : ℂ_[ℓ]} (hs : s ≠ 0) (a : ℂ_[ℓ] → ℕ) :
    (∑ i : ZMod q, a ((HeckeNorm.ζ ℓ q i : ℂ_[ℓ]) * s)) =
      ∑ w ∈ Polynomial.nthRootsFinset q (s ^ q), a w := by
  refine Finset.sum_bij (fun i _ => (HeckeNorm.ζ ℓ q i : ℂ_[ℓ]) * s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [Polynomial.mem_nthRootsFinset (NeZero.pos q),mul_pow,HeckeNorm.coe_ζ_pow,one_mul]
  · intro i _ j _ he
    exact HeckeNorm.coe_ζ_injective ℓ q (mul_right_cancel₀ hs he)
  · intro w hw
    obtain ⟨i,hi,_⟩ := (HeckeNorm.roots_param ℓ q hs w).mp
      ((Polynomial.mem_nthRootsFinset (NeZero.pos q) _).mp hw)
    exact ⟨i,Finset.mem_univ _,hi⟩

theorem hecke_good (q : ℕ) [NeZero q]
    (he : substXPow q N₁ = substXPow q (substXPow q f₁) *
      ∏ i : ZMod q, rescale (HeckeNorm.ζ ℓ q i) f₁)
    (ha : ∀ w : ℂ_[ℓ], w ≠ 0 → ‖w‖ < 1 → PointOrder w f₁ (a w))
    (hb : PointOrder z N₁ n) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    n = a (z ^ q) + ∑ w ∈ Polynomial.nthRootsFinset q z, a w := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos q)
  have hs₀ : s ≠ 0 := fun h => hz (hs.symm.trans (by rw [h,zero_pow (NeZero.ne q)]))
  have hs₁ : ‖s‖ < 1 := by
    by_contra! h
    exact hz₁.not_ge (by rw [← hs,norm_pow]; exact one_le_pow₀ h)
  have hzq : ‖z ^ q‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz₁ (NeZero.ne q)
  have hx := (ha _ (pow_ne_zero q hz) hzq).substXPow q hz hz₁
  have hsum := sum_rotations q hs₀ a
  rw [hs] at hsum
  rw [← hsum]
  have hb' : PointOrder (s ^ q) N₁ n := hs.symm ▸ hb
  have hx' : PointOrder (s ^ q) (substXPow q f₁) (a (z ^ q)) := by rw [hs]; exact hx
  have hn := hb'.substXPow q hs₀ hs₁
  rw [he] at hn
  refine hn.unique ?_ hs₀
  apply (hx'.substXPow q hs₀ hs₁).mul
  refine PointOrder.prod Finset.univ (fun i => rescale (HeckeNorm.ζ ℓ q i) f₁)
    (fun i => a ((HeckeNorm.ζ ℓ q i : ℂ_[ℓ]) * s)) hs₀ hs₁ ?_
  intro i _
  have hne := mul_ne_zero (HeckeNorm.ζ ℓ q i).ne_zero hs₀
  have hl : ‖(HeckeNorm.ζ ℓ q i : ℂ_[ℓ]) * s‖ < 1 := by
    rw [norm_mul,HeckeNorm.norm_ζ,one_mul]
    exact hs₁
  exact (ha _ hne hl).rescale (HeckeNorm.norm_ζ ℓ q i)

/-- No nonvanishing assumption on the additional factor is required. -/
theorem hecke_factor (p : ℕ) [NeZero p] {G : ℂ_[ℓ]⸨X⸩} {m : ℕ}
    (he : N₁ = substXPow p f₁ * G) (hG : CoeffBounded G)
    (ha : PointOrder (z ^ p) f₁ m)
    (hb : PointOrder z N₁ n) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    m ≤ n := by
  rw [he] at hb
  refine (ha.substXPow p hz hz₁).le_of_mul hb hz ?_
  intro ρ hr hr₁
  obtain ⟨d,hd⟩ := exists_pole G
  exact ⟨d,clearPole d G,hG.restricted d ((norm_nonneg z).trans_lt hr) hr₁,coe_clearPole hd⟩

theorem bounded_rescale {L : Type*} [NormedField L] {F : L⸨X⸩} (hF : CoeffBounded F)
    {u : Lˣ} (hu : ‖(u : L)‖ = 1) : CoeffBounded (rescale u F) := by
  obtain ⟨B,hB⟩ := hF
  refine ⟨B,fun i => ?_⟩
  change ‖↑(u ^ i) * F.coeff i‖ ≤ B
  rw [norm_mul,Units.val_zpow_eq_zpow_val,norm_zpow,hu,one_zpow,one_mul]
  exact hB i

theorem hecke_bad (p : ℕ) [NeZero p]
    (he : N₁ = substXPow p f₁ * ∏ i ∈ Finset.univ.erase (0 : ZMod p),
      rescale (HeckeNorm.ζ ℓ p i) f₂)
    (h₂ : CoeffBounded f₂)
    (ha : ∀ w : ℂ_[ℓ], w ≠ 0 → ‖w‖ < 1 → PointOrder w f₁ (a w))
    (hb : PointOrder z N₁ n) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    a (z ^ p) ≤ n := by
  have hp : ‖z ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz₁ (NeZero.ne p)
  exact hecke_factor p he (CoeffBounded.prod fun i _ =>
    bounded_rescale h₂ (HeckeNorm.norm_ζ ℓ p i)) (ha _ (pow_ne_zero p hz) hp) hb hz hz₁

/-- The exponents in the two inputs agree with HeckeNorm.good_expansion
and HeckeNorm.bad_expansion, respectively. -/
theorem hecke (p q : ℕ) [NeZero p] [NeZero q]
    (hgood : q ≠ p → substXPow q N₁ = substXPow q (substXPow q f₁) *
      ∏ i : ZMod q, rescale (HeckeNorm.ζ ℓ q i) f₁)
    (hbad : q = p → N₁ = substXPow p f₁ * ∏ i ∈ Finset.univ.erase (0 : ZMod p),
      rescale (HeckeNorm.ζ ℓ p i) f₂)
    (h₂ : CoeffBounded f₂)
    (ha : ∀ w : ℂ_[ℓ], w ≠ 0 → ‖w‖ < 1 → PointOrder w f₁ (a w))
    (hb : PointOrder z N₁ n) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    a (z ^ q) + (if q = p then 0 else ∑ w ∈ Polynomial.nthRootsFinset q z, a w) ≤ n := by
  by_cases h : q = p
  · rw [ite_eq_left h,add_zero,h]
    exact hecke_bad p (hbad h) h₂ ha hb hz hz₁
  · rw [ite_eq_right h]
    exact (hecke_good q (hgood h) ha hb hz hz₁).ge

end DiskOrder

end
end DiskOrderHecke
