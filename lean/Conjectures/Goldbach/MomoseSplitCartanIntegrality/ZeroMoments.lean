import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ArtinAssembly
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalCounts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LogPairing
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskClearing
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisionTheorem
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOperators

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ZeroMoments in the Goldbach archive (Apache-2.0).

section DiskPrepared

/-!
A small perturbation of the constant section exhausts the global zero
divisor. The logarithms of complete fibres therefore give an exact
identity for the tested Laurent series of the perturbation.
-/

open Curve PrincipalPart CuspMove CuspEval CuspField DiskDivision MazurQuotient
open scoped Classical LaurentSeries PowerSeries
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y) {ρ e : ℝ} {n : ℕ}

theorem clear_identity (ℓ : ℕ) [Fact ℓ.Prime] {f : ℚ⸨X⸩} (hp : PoleLE f n) :
    DiskLog.parameter ℓ ^ n * extend ℓ f = (clearRat ℓ n f : ℂ_[ℓ]⸨X⸩) := by
  rw [parameter_pow,coe_clearRat ℓ hp]

theorem clear_eq {f : ℚ⸨X⸩} (hp : PoleLE f n) {F : ℂ_[ℓ]⟦X⟧}
    (h : DiskLog.parameter ℓ ^ n * extend ℓ f = (F : ℂ_[ℓ]⸨X⸩)) :
    clearRat ℓ n f = F := by
  rw [clear_identity ℓ hp] at h
  exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h

theorem zero_multiset_ne {F : ℂ_[ℓ]⟦X⟧} {Z : Multiset ℂ_[ℓ]}
    (hρ : 0 < ρ) (h : ZerosOn ρ F Z) : F ≠ 0 := by
  obtain ⟨U,_,hU,he⟩ := h.order 0 (by rw [norm_zero];exact hρ.le)
  rw [map_zero,sub_zero] at he
  rw [he]
  apply mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
  intro hzero
  apply hU
  rw [value_zero_eq,hzero,map_zero]

theorem section_data {f : D.o.affineRing} (hp : PoleLE (D.e f.val) n)
    (hρ : 0 < ρ) (hρ' : ρ < 1) {Z : Multiset ℂ_[ℓ]}
    (hZ : ZerosOn ρ (clearRat ℓ n (D.e f.val)) Z) :
    f ≠ 0 ∧ 0 ≤ div ℚ f.val + point D.o n ∧
    (div ℚ f.val + point D.o n).deg = n ∧
    (fibres D r ℓ).localize ρ (div ℚ f.val + point D.o n) = cycle Z := by
  haveI := D.functionField r
  have hf : f.val ≠ 0 := by
    intro h
    apply zero_multiset_ne hρ hZ
    ext i
    rw [coeff_clearRat,h,map_zero,HahnSeries.coeff_zero,map_zero,map_zero]
  have hn : f ≠ 0 := fun h => hf (congrArg Subtype.val h)
  refine ⟨hn,(Curve.Divisor.mem_sections_iff_div_add_nonneg hf).mp
    (D.mem_V.mpr ⟨f.property,hp⟩),?_,localize_equals_cycle D r hρ hρ' hn hp hZ⟩
  rw [map_add,deg_div,zero_add,point_degree D.deg_o]

variable (hJ : D.e D.x = PhiPrime.JOver ℚ) (hl : 11 ≤ p)
    (law : AbsoluteLaw p) {H : Test p} (ht : CMTest H)
    {f : D.o.affineRing} {E : ℂ_[p]⟦X⟧}

include r hJ hl law ht

theorem prepared_sum (hp : PoleLE (D.e f.val) n) (hE : Bound ρ E e)
    (he : e < ρ ^ n) (hρ : ρ < 1)
    (h : DiskLog.parameter p ^ n * extend p (D.e f.val) =
      (PowerSeries.X ^ n + E : ℂ_[p]⟦X⟧)) :
    ((prepared n E).roots.map (primitiveOf H)).sum = 0 := by
  have hZ := zerosOn_prepared hE he
  rw [←clear_eq hp h] at hZ
  obtain ⟨_,hpos,hdeg,hloc⟩ := section_data D r hp hE.pos hρ hZ
  have hc : (fibres D r p).count ρ (div ℚ f.val + point D.o n) =
      (div ℚ f.val + point D.o n).deg := by
    rw [←Fibres.degree_localize,hloc,cycle_degree,prepared_card,hdeg]
  have h₀ := complete_zero D r hJ hl law ht hpos hc
  rwa [hloc,moment_cycle _ (fun z hz => (hZ.inside z hz).trans hρ)] at h₀

theorem prepared_test (hp : PoleLE (D.e f.val) n) (hE : Bound ρ E e)
    (he : e < ρ ^ n) (hρ : ρ < 1)
    (h : DiskLog.parameter p ^ n * extend p (D.e f.val) =
      (PowerSeries.X ^ n + E : ℂ_[p]⟦X⟧)) :
    DiskLog.HasLog ρ (differential
      (nextCoeffs (ColemanLog.coeffs (YapNorm.logDerivative (YapNorm.coleman H.series)))))
      (extend p (D.e f.val)) 0 :=
  prepared_log hE he hρ h (shifted_bound (ColemanLog.norm_coeffs_le_one _)) rfl
    (prepared_sum D r hJ hl law ht hp hE he hρ h)

end CuspZeros

end
end DiskPrepared

section DiskClearZeros

/-! A clearing function is a section with a complete small zero divisor.
The pole allowance may include additional copies of the cusp. -/

open Curve CuspField CuspMove CuspEval DiskDivision PrincipalPart
open scoped Classical LaurentSeries PowerSeries
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y) {ρ η : ℝ} {d : ℕ}
    {g : D.o.affineRing}

theorem close_clear {f : ℚ⸨X⸩} (hf : PoleLE f d) {e : ℝ}
    (h : DiskLog.Bound ρ (extend ℓ f - 1) e)
    (hr : PowerSeries.IsRestricted ρ (clearRat ℓ d f)) :
    Bound ρ (clearRat ℓ d f - PowerSeries.X ^ d) (ρ ^ d * e) := by
  have hh := (DiskLog.Bound.single h.pos (d:ℤ) (1:ℂ_[ℓ])).mul h
  rw [norm_one,one_mul,zpow_natCast,mul_sub,mul_one,←coe_clearRat ℓ hf,
    ←HahnSeries.ofPowerSeries_X_pow,←map_sub] at hh
  refine ⟨h.pos,hr.sub (DiskOrder.restricted_X_pow ρ d),fun i => ?_⟩
  have hi := hh.le (i:ℤ)
  rwa [LaurentSeries.coeff_coe_powerSeries,zpow_natCast] at hi

theorem small_cleared (hg : g ≠ 0) (hE : 0 ≤ div ℚ g.val + point D.o d)
    (hη : 0 < η) (hρ : η < ρ) (hρ' : ρ < 1)
    (hb : DiskLog.Bound ρ (extend ℓ (D.e g.val) - 1) (η / ρ)) :
    (fibres D r ℓ).count ρ (div ℚ g.val + point D.o d) =
      (div ℚ g.val + point D.o d).deg := by
  haveI := D.functionField r
  have hρ₀ := hη.trans hρ
  have hp : PoleLE (D.e g.val) d := (D.mem_V.mp
    ((Curve.Divisor.mem_sections_iff_div_add_nonneg
      (show g.val ≠ 0 from fun h => hg (Subtype.ext h))).mpr hE)).2
  have hF := close_clear hp hb (D.restricted_clearAffine r ℓ g d hρ₀ hρ')
  have hs : ρ ^ d * (η / ρ) < ρ ^ d :=
    mul_lt_of_lt_one_right (pow_pos hρ₀ d) ((div_lt_one hρ₀).mpr hρ)
  have hZ := zerosOn_prepared hF hs
  have hx : PowerSeries.X ^ d + (clearRat ℓ d (D.e g.val) - PowerSeries.X ^ d) =
      clearRat ℓ d (D.e g.val) := by abel
  rw [hx] at hZ
  rw [count_equals_card D r hρ₀ hρ' hg hp hZ,prepared_card,map_add,deg_div,
    point_degree D.deg_o,zero_add]

theorem clear_small (hJ : D.e D.x = PhiPrime.JOver ℚ)
    {E : Curve.Divisor ℚ K} (hE : 0 ≤ E) (hc : (fibres D r ℓ).count η E = E.deg)
    (hη : 0 < η) (hρ : η < ρ) (hρ' : ρ < 1) :
    ∃ B : Curve.Divisor ℚ K, E ≤ B ∧ (p^2 : ℕ) ≤ B.deg ∧
      isPrincipal (centered D.o B) ∧ (fibres D r ℓ).Full B ∧
      DiskHecke.small ρ ((fibres D r ℓ).localize 1 B) := by
  haveI := D.functionField r
  obtain ⟨g,d,hg,hd,he,hb⟩ :=
    DiskClear.exists_clear_divisor D r hJ ℓ E η hη (hρ.trans hρ') hE hc
  let B := div ℚ g.val + point D.o d
  have hs := small_cleared D r hg (hE.trans he) hη hρ hρ' (hb ρ hρ hρ'.le)
  have hd' : B.deg = d := by rw [map_add,deg_div,zero_add,point_degree D.deg_o]
  refine ⟨B,he,?_,?_,full_of_count (hE.trans he) hs,small_of_count (hE.trans he) hs⟩
  · rw [hd']
    exact_mod_cast hd
  · refine ⟨g.val,fun h => hg (Subtype.ext h),?_⟩
    rw [centered,hd']
    exact (add_sub_cancel_right _ _).symm

end CuspZeros

end
end DiskClearZeros

section DiskDominantIndex

/-! A left neighborhood of each radius has a unique dominant index.
At the endpoint it is the least index attaining the maximum. -/

noncomputable section

open PowerSeries Filter Topology
open scoped Classical

namespace DiskDominant

variable {K : Type*} [NormedField K] {F : PowerSeries K} {ρ σ η : ℝ} {k : ℕ}

def weight (F : PowerSeries K) (ρ : ℝ) (i : ℕ) : ℝ := ‖coeff i F‖ * ρ ^ i

def Dominates (F : PowerSeries K) (ρ : ℝ) (k : ℕ) : Prop :=
  ∀ i : ℕ, i ≠ k → weight F ρ i < weight F ρ k

structure FirstMax (F : PowerSeries K) (ρ : ℝ) (k : ℕ) : Prop where
  positive : 0 < weight F ρ k
  maximal : ∀ i, weight F ρ i ≤ weight F ρ k
  lower : ∀ i < k, weight F ρ i < weight F ρ k

theorem weight_nonneg (F : PowerSeries K) (hρ : 0 ≤ ρ) (i : ℕ) :
    0 ≤ weight F ρ i := mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)

theorem exists_max (hρ : 0 < ρ) (hf : IsRestricted ρ F) :
    ∃ k, ∀ i, weight F ρ i ≤ weight F ρ k := by
  by_cases hz : F = 0
  · exact ⟨0, fun i => by simp [weight, hz]⟩
  have hex : ∃ j, coeff j F ≠ 0 := by
    by_contra! h
    exact hz (PowerSeries.ext fun j => by rw [h, map_zero])
  obtain ⟨j, hj⟩ := hex
  have hpos : 0 < weight F ρ j := mul_pos (norm_pos_iff.mpr hj) (pow_pos hρ _)
  have ht : Tendsto (weight F ρ) atTop (𝓝 0) := (isRestricted_iff' ρ F).mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr
    (lt_of_not_ge fun h => (lt_irrefl (weight F ρ j)) (hN j h))
  obtain ⟨k, _, hk⟩ := (Finset.range N).exists_max_image (weight F ρ) ⟨j, hjN⟩
  refine ⟨k, fun i => ?_⟩
  by_cases hi : i < N
  · exact hk i (Finset.mem_range.mpr hi)
  · exact (le_of_lt (hN i (le_of_not_gt hi))).trans (hk j hjN)

theorem exists_firstMax (hρ : 0 < ρ) (hf : IsRestricted ρ F) (hne : F ≠ 0) :
    ∃ k, FirstMax F ρ k := by
  have hex := exists_max hρ hf
  let k := Nat.find hex
  have hk : ∀ i, weight F ρ i ≤ weight F ρ k := Nat.find_spec hex
  refine ⟨k, ?_, hk, ?_⟩
  · by_contra! h
    apply hne
    ext i
    have hi : ‖coeff i F‖ * ρ ^ i ≤ 0 := (hk i).trans h
    rw [map_zero]
    by_contra hne'
    exact (mul_pos (norm_pos_iff.mpr hne') (pow_pos hρ i)).not_ge hi
  · intro i hi
    exact lt_of_le_of_ne (hk i) (fun he => Nat.find_min hex hi
      (fun j => (hk j).trans he.ge))

theorem weight_rescale (F : PowerSeries K) (hρ : 0 < ρ) (σ : ℝ) (i : ℕ) :
    weight F σ i = weight F ρ i * (σ / ρ) ^ i := by
  rw [weight, weight, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero i hρ.ne')]

theorem FirstMax.higher (h : FirstMax F ρ k) (hσ : 0 < σ) (hσρ : σ < ρ)
    {i : ℕ} (hi : k < i) : weight F σ i < weight F σ k := by
  have hρ := hσ.trans hσρ
  rw [weight_rescale F hρ σ i, weight_rescale F hρ σ k]
  exact (mul_le_mul_of_nonneg_right (h.maximal i)
    (pow_nonneg (div_pos hσ hρ).le i)).trans_lt
      (mul_lt_mul_of_pos_left
        (pow_lt_pow_right_of_lt_one₀ (div_pos hσ hρ) ((div_lt_one hρ).mpr hσρ) hi) h.positive)

theorem FirstMax.exists_dominant (h : FirstMax F ρ k) (hη : 0 ≤ η) (hηρ : η < ρ) :
    ∃ σ : ℝ, η < σ ∧ σ < ρ ∧ Dominates F σ k := by
  have ht (i : ℕ) : Tendsto (fun r => weight F r i) (𝓝[<] ρ) (𝓝 (weight F ρ i)) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] ρ) (𝓝 ρ) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (hid.pow i).const_mul ‖coeff i F‖
  have hlow : ∀ᶠ r in 𝓝[<] ρ, ∀ i ∈ Finset.range k, weight F r i < weight F r k := by
    rw [eventually_all_finset]
    exact fun i hi => (ht i).eventually_lt (ht k) (h.lower i (Finset.mem_range.mp hi))
  have hleft : ∀ᶠ r in 𝓝[<] ρ, η < r :=
    (eventually_gt_nhds hηρ).filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ r in 𝓝[<] ρ, r < ρ := self_mem_nhdsWithin
  obtain ⟨r, hlo, hl, hr⟩ := (hlow.and (hleft.and hright)).exists
  refine ⟨r, hl, hr, fun i hi => ?_⟩
  rcases lt_or_gt_of_ne hi with hi' | hi'
  · exact hlo i (Finset.mem_range.mpr hi')
  · exact h.higher (hη.trans_lt hl) hr hi'

end DiskDominant

end
end DiskDominantIndex

section DiskDominantNormalize

/-! Normalize the strictly dominant coefficient. Decay upgrades the pointwise
strict inequalities to one strict bound for the whole error series. -/

noncomputable section

open PowerSeries DiskDivision

namespace DiskDominant

variable {K : Type*} [NormedField K] {F : PowerSeries K} {ρ : ℝ} {k : ℕ}

theorem Dominates.ne_zero (h : Dominates F ρ k) (hρ : 0 < ρ) : coeff k F ≠ 0 := by
  have hp := (weight_nonneg F hρ.le (k + 1)).trans_lt (h (k + 1) (by omega))
  intro hz
  rw [weight, hz, norm_zero, zero_mul] at hp
  exact lt_irrefl _ hp

theorem Dominates.error (h : Dominates F ρ k) (hρ : 0 < ρ) (i : ℕ) :
    weight ((coeff k F)⁻¹ • F - X ^ k) ρ i < ρ ^ k := by
  have hn := h.ne_zero hρ
  rw [weight, map_sub, map_smul, smul_eq_mul, coeff_X_pow]
  by_cases hi : i = k
  · rw [if_pos hi, hi, inv_mul_cancel₀ hn, sub_self, norm_zero, zero_mul]
    exact pow_pos hρ k
  · rw [if_neg hi, sub_zero, norm_mul, norm_inv, mul_assoc,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hn)]
    exact h i hi

theorem Dominates.normalize [IsUltrametricDist K] (h : Dominates F ρ k)
    (hρ : 0 < ρ) (hf : IsRestricted ρ F) :
    ∃ e : ℝ, e < ρ ^ k ∧ Bound ρ ((coeff k F)⁻¹ • F - X ^ k) e := by
  have hx : IsRestricted ρ (X ^ k : PowerSeries K) := by
    simpa only [Polynomial.coe_pow, Polynomial.coe_X] using
      restricted_poly ρ ((Polynomial.X : Polynomial K) ^ k)
  have hr : IsRestricted ρ ((coeff k F)⁻¹ • F - X ^ k) :=
    ((Bound.of_restricted hρ hf).smul ((coeff k F)⁻¹)).restricted.sub hx
  obtain ⟨j, hj⟩ := exists_max hρ hr
  exact ⟨_, h.error hρ j, hρ, hr, hj⟩

end DiskDominant

end
end DiskDominantNormalize

section DiskDominantZeros

/-! Identify a dominant index by comparing multiplicities, allowing a different
radius of convergence for each of the given cofactors. -/

noncomputable section

open PowerSeries DiskDivision
open scoped Classical

namespace DiskDominant

variable {K : Type*} [NormedField K] {F : PowerSeries K} {Z : Multiset K}
variable {ρ σ : ℝ} {z : K} {k : ℕ}

/-- One local witness for every point, plus completeness of the list on the open disk. -/
structure ListsZeros (F : PowerSeries K) (Z : Multiset K) : Prop where
  order : ∀ z ∈ Z, ∃ r : ℝ, ‖z‖ ≤ r ∧ HasOrder r F z (Z.count z)
  covers : ∀ z : K, ‖z‖ < 1 → diskValue F z = 0 → z ∈ Z

theorem ListsZeros.ne_zero (hz : ListsZeros F Z) : F ≠ 0 := by
  intro h
  have h0 : diskValue F 0 = 0 := by simp [h, diskValue]
  obtain ⟨r, _, H, _, hH, he⟩ := hz.order 0 (hz.covers 0 (by simp) h0)
  rw [h, map_zero, sub_zero] at he
  have hh := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  exact hH (by simp [hh, diskValue])

theorem shrink_order (h : HasOrder ρ F z k) (hσ : 0 ≤ σ) (hle : σ ≤ ρ) :
    HasOrder σ F z k := by
  obtain ⟨H, hH, hn, he⟩ := h
  refine ⟨H, (isRestricted_iff' σ _).mpr ?_, hn, he⟩
  exact squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hσ i))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ hle i) (norm_nonneg _))
    ((isRestricted_iff' ρ _).mp hH)

theorem value_smul (a : K) (F : PowerSeries K) (z : K) :
    diskValue (a • F) z = a * diskValue F z := by
  simp only [diskValue, map_smul, smul_eq_mul, mul_assoc, tsum_mul_left]

variable [IsUltrametricDist K] [CompleteSpace K]

theorem order_smul (h : HasOrder ρ F z k) (hz : ‖z‖ ≤ ρ) {a : K} (ha : a ≠ 0) :
    HasOrder ρ (a • F) z k := by
  have hu : UnitOn ρ (C a) := by
    refine ⟨isRestricted_C _ _, C (a⁻¹), isRestricted_C _ _, ?_⟩
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rw [smul_eq_C_mul, mul_comm]
  exact h.mul_unit hu hz

theorem ListsZeros.unique_normalized (h : ListsZeros F Z) (hρ : ρ < 1)
    (hin : ∀ z ∈ Z, ‖z‖ < ρ) {a : K} (ha : a ≠ 0) {Y : Multiset K}
    (hy : ZerosOn ρ (a • F) Y) : Y = Z := by
  apply Multiset.ext.mpr
  intro z
  by_cases hz : z ∈ Z
  · obtain ⟨r, hr, ho⟩ := h.order z hz
    have hzρ := (hin z hz).le
    have hz' := le_min hzρ hr
    have hm := (norm_nonneg z).trans hz'
    exact (shrink_order (hy.order z hzρ) hm (min_le_left ρ r)).unique
      (shrink_order (order_smul ho hr ha) hm (min_le_right ρ r)) hz'
  · have hn : z ∉ Y := by
      intro hzy
      have hzρ := hy.inside z hzy
      have hv := (hy.mem_iff z hzρ.le).mp hzy
      rw [value_smul] at hv
      exact hz (h.covers z (hzρ.trans hρ) ((mul_eq_zero.mp hv).resolve_left ha))
    rw [Multiset.count_eq_zero_of_notMem hn, Multiset.count_eq_zero_of_notMem hz]

theorem Dominates.index_eq_card [IsAlgClosed K] (h : Dominates F ρ k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hf : IsRestricted ρ F)
    (hz : ListsZeros F Z) (hin : ∀ z ∈ Z, ‖z‖ < ρ) : k = Z.card := by
  obtain ⟨e, he, hb⟩ := h.normalize hρ hf
  have hy := zerosOn_prepared hb he
  have hsum : X ^ k + ((coeff k F)⁻¹ • F - X ^ k) = (coeff k F)⁻¹ • F := by abel
  rw [hsum] at hy
  have hid := hz.unique_normalized hρ₁ hin (inv_ne_zero (h.ne_zero hρ)) hy
  exact (prepared_card k ((coeff k F)⁻¹ • F - X ^ k)).symm.trans (congrArg Multiset.card hid)

end DiskDominant

end
end DiskDominantZeros

section DiskDominant

/-! Converse to preparation on a fixed closed disk. If the listed zeros account
for the open unit disk and lie strictly inside ρ, the coefficient of index
Z.card is strictly dominant at ρ itself. -/

noncomputable section

open PowerSeries DiskDivision
open scoped Classical

namespace DiskDominant

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
variable {ρ η : ℝ} {F : PowerSeries K} {n : ℕ} {Z : Multiset K}

def Analytic (F : PowerSeries K) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 → IsRestricted σ F

/-- Shrink the radius while retaining every point of the finite multiset. -/
theorem smaller_disk (hρ : 0 < ρ) (hin : ∀ z ∈ Z, ‖z‖ < ρ) :
    ∃ η : ℝ, 0 ≤ η ∧ η < ρ ∧ ∀ z ∈ Z, ‖z‖ ≤ η := by
  by_cases h : Z.toFinset.Nonempty
  · obtain ⟨z, hz, hm⟩ := Z.toFinset.exists_max_image (fun t => ‖t‖) h
    exact ⟨‖z‖, norm_nonneg _, hin z (Multiset.mem_toFinset.mp hz),
      fun y hy => hm y (Multiset.mem_toFinset.mpr hy)⟩
  · exact ⟨0, le_rfl, hρ, fun z hz => (h ⟨z, Multiset.mem_toFinset.mpr hz⟩).elim⟩

theorem firstMax_card (hf : Analytic F) (hz : ListsZeros F Z)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hin : ∀ z ∈ Z, ‖z‖ < ρ) :
    FirstMax F ρ Z.card := by
  obtain ⟨k, hk⟩ := exists_firstMax hρ (hf ρ hρ hρ₁) hz.ne_zero
  obtain ⟨η, hη, hηρ, hl⟩ := smaller_disk hρ hin
  obtain ⟨σ, hησ, hσρ, hs⟩ := hk.exists_dominant hη hηρ
  have hσ := hη.trans_lt hησ
  have hσ₁ := hσρ.trans hρ₁
  have he := hs.index_eq_card hσ hσ₁ (hf σ hσ hσ₁) hz
    (fun z h => (hl z h).trans_lt hησ)
  exact he ▸ hk

/-- The same least maximizer at any larger radius rules out ties above the
index at the given radius. No value-group condition is needed on ρ. -/
theorem dominant_card (hf : Analytic F) (hz : ListsZeros F Z)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hin : ∀ z ∈ Z, ‖z‖ < ρ) :
    Dominates F ρ Z.card := by
  obtain ⟨σ, hρσ, hσ₁⟩ := exists_between hρ₁
  have hl := firstMax_card hf hz hρ hρ₁ hin
  have hr := firstMax_card hf hz (hρ.trans hρσ) hσ₁ (fun z h => (hin z h).trans hρσ)
  intro i hi
  rcases lt_or_gt_of_ne hi with h | h
  · exact hl.lower i h
  · exact hr.higher hρ hρσ h

/-- The normalizing constant may be taken to be exactly the inverse n-th coefficient. -/
theorem normalize_at (hf : Analytic F) (hz : ListsZeros F Z) (hc : Z.card = n)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hin : ∀ z ∈ Z, ‖z‖ < ρ) :
    coeff n F ≠ 0 ∧ ∃ e : ℝ, e < ρ ^ n ∧ Bound ρ ((coeff n F)⁻¹ • F - X ^ n) e := by
  have h := dominant_card hf hz hρ hρ₁ hin
  rw [hc] at h
  exact ⟨h.ne_zero hρ, h.normalize hρ (hf ρ hρ hρ₁)⟩

/-- Fixed-radius form with independent local order witnesses. -/
theorem exists_normalization (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hf : ∀ σ : ℝ, 0 < σ → σ < 1 → IsRestricted σ F)
    (hc : Z.card = n) (hin : ∀ z ∈ Z, ‖z‖ < ρ)
    (ho : ∀ z ∈ Z, ∃ r : ℝ, ‖z‖ < r ∧ HasOrder r F z (Z.count z))
    (hzero : ∀ z : K, ‖z‖ < 1 → diskValue F z = 0 → z ∈ Z) :
    ∃ a : K, a ≠ 0 ∧ ∃ e : ℝ, e < ρ ^ n ∧ Bound ρ (a • F - X ^ n) e := by
  have hz : ListsZeros F Z := by
    refine ⟨fun z h => ?_, hzero⟩
    obtain ⟨r, hr, hm⟩ := ho z h
    exact ⟨r, hr.le, hm⟩
  obtain ⟨hn, h⟩ := normalize_at hf hz hc hρ hρ₁ hin
  exact ⟨_, inv_ne_zero hn, h⟩

/-- The listed multiset is exactly the roots of the normalized prepared polynomial. -/
theorem prepared_roots (hf : Analytic F) (hz : ListsZeros F Z) (hc : Z.card = n)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hin : ∀ z ∈ Z, ‖z‖ < ρ) :
    (prepared n ((coeff n F)⁻¹ • F - X ^ n)).roots = Z := by
  obtain ⟨hn, e, he, hb⟩ := normalize_at hf hz hc hρ hρ₁ hin
  have hy := zerosOn_prepared hb he
  have hsum : X ^ n + ((coeff n F)⁻¹ • F - X ^ n) = (coeff n F)⁻¹ • F := by abel
  rw [hsum] at hy
  exact hz.unique_normalized hρ₁ hin (inv_ne_zero hn) hy

end DiskDominant

end
end DiskDominant

section DiskForward

/-! Principal divisors in a complete disk pair trivially with every
orthogonal differential over the completed coefficient field. -/

open Curve CuspField CuspMove CuspEval DiskDivision PrincipalPart CuspOperators
open scoped Classical LaurentSeries PowerSeries TensorProduct
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

set_option maxHeartbeats 210000 in
theorem nonzero_clear {f : ℚ⸨X⸩} {d : ℕ} (hp : PoleLE f d)
    (hf : f ≠ 0) : clearRat ℓ d f ≠ 0 := by
  intro h
  have h₀ := clear_identity ℓ hp
  rw [h,map_zero] at h₀
  exact mul_ne_zero (pow_ne_zero _ (DiskLog.parameter_ne_zero _))
    ((map_ne_zero (extend ℓ)).mpr hf) h₀

set_option maxHeartbeats 210000 in
theorem zeros_of_scale {F : ℂ_[ℓ]⟦X⟧} {a : ℂ_[ℓ]} {ρ : ℝ} {Z : Multiset ℂ_[ℓ]}
    (ha : a ≠ 0) (h : ZerosOn ρ (a • F) Z) : ZerosOn ρ F Z := by
  refine ⟨h.inside,fun z hz => ?_,fun z hz => ?_⟩
  · rw [h.mem_iff z hz,DiskDominant.value_smul,mul_eq_zero,or_iff_right ha]
  · simpa only [inv_smul_smul₀ ha] using DiskDominant.order_smul
      (h.order z hz) hz (inv_ne_zero ha)

set_option maxHeartbeats 210000 in
theorem scaled_preparation {F : ℂ_[ℓ]⟦X⟧} (hf : DiskDominant.Analytic F) (hn : F ≠ 0)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ (ρ : ℝ) (k : ℕ) (a : ℂ_[ℓ]) (e : ℝ), η < ρ ∧ ρ < 1 ∧ a ≠ 0 ∧
      e < ρ ^ k ∧ Bound ρ (a • F - PowerSeries.X ^ k) e := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hη'
  have hσ₀ := hη.trans hσ
  obtain ⟨k,hk⟩ := DiskDominant.exists_firstMax hσ₀ (hf σ hσ₀ hσ') hn
  obtain ⟨ρ,hρ,hρ',hd⟩ := hk.exists_dominant hη.le hσ
  have hρ₀ := hη.trans hρ
  obtain ⟨e,he,hb⟩ := hd.normalize hρ₀ (hf ρ hρ₀ (hρ'.trans hσ'))
  exact ⟨ρ,k,_,e,hρ,hρ'.trans hσ',inv_ne_zero (hd.ne_zero hρ₀),he,hb⟩

set_option maxHeartbeats 210000 in
theorem orthogonal_powers (f : D.o.affineRing)
    {b : ℕ → ℂ_[ℓ]} (hb : b ∈ orthogonal D.tests ℂ_[ℓ]) (m : ℕ) :
    (extend ℓ (D.e f.val) ^ m * differential (nextCoeffs b)).coeff 0 = 0 := by
  rw [←map_pow,←map_pow,shifted_differential]
  have ht := mem_orthogonal.mp hb (D.e (f.val ^ m))
    (D.mem_tests.mpr ⟨_,pow_mem f.property m,rfl⟩)
  rw [pair_eq_constant] at ht
  exact ht

set_option maxHeartbeats 210000 in
theorem sum_prepared {n : ℕ} {ρ e : ℝ} {f : ℚ⸨X⸩} (hp : PoleLE f n)
    {b : ℕ → ℂ_[ℓ]} {B : ℝ} (hb : ∀ i, ‖b i‖ ≤ B)
    (hr : ∀ m : ℕ, (extend ℓ f ^ m * differential (nextCoeffs b)).coeff 0 = 0)
    {a : ℂ_[ℓ]} (hE : Bound ρ (a • clearRat ℓ n f - PowerSeries.X ^ n) e)
    (he : e < ρ ^ n) (hρ : ρ < 1) :
    ((prepared n (a • clearRat ℓ n f - PowerSeries.X ^ n)).roots.map
      (ColemanLog.primitive b)).sum = 0 := by
  have hb' : b = fun i => nextCoeffs b (i+1) := funext fun _ => rfl
  rw [hb']
  refine DiskLog.sum_primitive_of_preparation (p := ℓ) (L := n) (a := nextCoeffs b)
    (E := a • clearRat ℓ n f - PowerSeries.X ^ n) (f := HahnSeries.C a * extend ℓ f)
    hE he hρ ?_ (shifted_bound hb) rfl ?_
  · have hs : PowerSeries.X ^ n + (a • clearRat ℓ n f - PowerSeries.X ^ n) =
        a • clearRat ℓ n f := by abel
    rw [mul_left_comm,clear_identity ℓ hp,hs,PowerSeries.smul_eq_C_mul,
      PowerSeries.coe_mul,PowerSeries.coe_C]
  · intro m
    rw [mul_pow,←map_pow,mul_assoc,HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,
      hr,mul_zero]

set_option maxHeartbeats 210000 in
theorem zero_on_section {n : ℕ} {f : D.o.affineRing}
    (hf : f ≠ 0) (hp : PoleLE (D.e f.val) n)
    (hfull : (fibres D r ℓ).Full (div ℚ f.val + point D.o n))
    (v : ℂ_[ℓ] ⊗[ℚ] (orthogonal D.tests ℚ)) :
    diskPairing (D.hasPoles r) ℓ
      ((fibres D r ℓ).localize 1 (div ℚ f.val + point D.o n)) v = 0 := by
  haveI := D.functionField r
  let E := div ℚ f.val + point D.o n
  have hn : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have hE : 0 ≤ E := (Curve.Divisor.mem_sections_iff_div_add_nonneg hn).mp
    (D.mem_V.mpr ⟨f.property,hp⟩)
  obtain ⟨η,hη,hη',hs⟩ := finite_radius ((fibres D r ℓ).localize 1 E)
  have ha : DiskDominant.Analytic (clearRat ℓ n (D.e f.val)) :=
    fun _ => D.restricted_clearAffine r ℓ f n
  obtain ⟨ρ,k,a,e,hρ,hρ',ha₀,he,hb⟩ :=
    scaled_preparation ha (nonzero_clear hp ((map_ne_zero D.e).mpr hn)) hη hη'
  have hZ := zerosOn_prepared hb he
  have hs' : PowerSeries.X ^ k + (a • clearRat ℓ n (D.e f.val) - PowerSeries.X ^ k) =
      a • clearRat ℓ n (D.e f.val) := by abel
  rw [hs'] at hZ
  have hZ' := zeros_of_scale ha₀ hZ
  have hρ₀ := hη.trans hρ
  have hc := hfull.small_count hE (hs.mono hρ.le)
  have hk := count_equals_card D r hρ₀ hρ' hf hp hZ'
  rw [hc,prepared_card,map_add,deg_div,zero_add,point_degree D.deg_o] at hk
  have heq : k = n := Nat.cast_injective (R := ℤ) hk.symm
  subst k
  rw [←(full_support hE hc).1,localize_equals_cycle D r hρ₀ hρ' hf hp hZ',
    diskPairing,moment_primitive,moment_cycle _ (fun z hz => (hZ'.inside z hz).trans hρ')]
  obtain ⟨B,hB⟩ := sequence_bounded (D.hasPoles r) v
  exact sum_prepared hp hB (orthogonal_powers D f (baseChange D.tests ℂ_[ℓ] v).property) hb he hρ'

end CuspZeros

end
end DiskForward

section DiskSigned

/-! A signed degree-zero divisor with small support is the difference
of two effective divisors of the same degree. The denominator section
is principal after subtracting the corresponding multiple of the cusp. -/

open Curve CuspField CuspMove CuspOperators
open scoped Classical TensorProduct
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y)
    {E : Curve.Divisor ℚ K}

theorem auxiliary_pair (hJ : D.e D.x = PhiPrime.JOver ℚ) (hd : E.deg = 0)
    (hE : (fibres D r ℓ).Full E) {η ρ : ℝ} (hη : 0 < η) (hρ : η < ρ) (hρ' : ρ < 1)
    (hs : DiskHecke.small η ((fibres D r ℓ).localize 1 E)) :
    ∃ A B : Curve.Divisor ℚ K, E = A-B ∧ 0 ≤ A ∧ 0 ≤ B ∧
      isPrincipal (centered D.o B) ∧ (p^2 : ℕ) ≤ A.deg ∧ A.deg = B.deg ∧
      (fibres D r ℓ).Full A ∧ (fibres D r ℓ).Full B ∧
      DiskHecke.small ρ ((fibres D r ℓ).localize 1 A) := by
  obtain ⟨Y,hy,hle,hc⟩ := negative_part hE hs
  obtain ⟨B,hb,hbd,hbp,hbf,hbs⟩ := clear_small D r hJ hy hc hη hρ hρ'
  have he : (E+B).deg = B.deg := by rw [map_add,hd,zero_add]
  exact ⟨E+B,B,(add_sub_cancel_right _ _).symm,neg_le_iff_add_nonneg'.mp (hle.trans hb),
    hy.trans hb,hbp,hbd.trans he.ge,he,hE.add hbf,hbf,localize_add_small (hs.mono hρ.le) hbs⟩

theorem center_pair {A B : Curve.Divisor ℚ K} (he : E = A-B) (hd : A.deg = B.deg) :
    E = centered D.o A - centered D.o B := by
  rw [centered,centered,hd,sub_sub_sub_cancel_right,he]

include r in
theorem section_of_effective (hE : 0 ≤ E) (he : isPrincipal (centered D.o E)) :
    ∃ (f : D.o.affineRing) (n : ℕ), f ≠ 0 ∧ PrincipalPart.PoleLE (D.e f.val) n ∧
      E = div ℚ f.val + point D.o n := by
  haveI := D.functionField r
  obtain ⟨f,hf,hdiv⟩ := he
  have ha := affine_of_centered hE hdiv
  let n := E.deg.toNat
  have hd : (n : ℤ) = E.deg := Int.toNat_of_nonneg (Curve.Divisor.deg_nonneg hE)
  have hz : div ℚ f + point D.o n = E := by
    rw [point,hd,hdiv,centered,sub_add_cancel]
  have hv : f ∈ D.V n := (Curve.Divisor.mem_sections_iff_div_add_nonneg hf).mpr
    (by change 0 ≤ div ℚ f + point D.o n; rwa [hz])
  exact ⟨⟨f,ha⟩,n,fun h => hf (congrArg Subtype.val h),(D.mem_V.mp hv).2,hz.symm⟩

theorem effective_zero (hE : 0 ≤ E) (he : isPrincipal (centered D.o E))
    (hf : (fibres D r ℓ).Full E) (v : ℂ_[ℓ] ⊗[ℚ] (PrincipalPart.orthogonal D.tests ℚ)) :
    diskPairing (D.hasPoles r) ℓ ((fibres D r ℓ).localize 1 E) v = 0 := by
  obtain ⟨f,n,hf₀,hp,rfl⟩ := section_of_effective D r hE he
  exact zero_on_section D r hf₀ hp hf v

theorem principal_zero (hJ : D.e D.x = PhiPrime.JOver ℚ) (he : isPrincipal E)
    (hf : (fibres D r ℓ).Full E) (v : ℂ_[ℓ] ⊗[ℚ] (PrincipalPart.orthogonal D.tests ℚ)) :
    diskPairing (D.hasPoles r) ℓ ((fibres D r ℓ).localize 1 E) v = 0 := by
  haveI := D.functionField r
  obtain ⟨η,hη,hη',hs⟩ := finite_radius ((fibres D r ℓ).localize 1 E)
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hη'
  obtain ⟨A,B,hAB,ha,hb,hp,_,hd,hfa,hfb,_⟩ :=
    auxiliary_pair D r hJ he.degree hf hη hρ hρ' hs
  have hpa : isPrincipal (centered D.o A) := by
    rw [center_pair D hAB hd] at he
    simpa only [sub_add_cancel] using he.add hp
  rw [hAB,map_sub,map_sub,LinearMap.sub_apply,effective_zero D r ha hpa hfa,
    effective_zero D r hb hp hfb,sub_zero]

end CuspZeros

end
end DiskSigned
