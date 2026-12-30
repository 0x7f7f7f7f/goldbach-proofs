import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.CapBounds

noncomputable section
open Finset
namespace PotentialRange
variable {d : ℕ} {s l u t : ℝ}

/-- Summing the tails in geometric annuli saves a full power compared
with a decomposition into annuli of unit width. -/
theorem weight_budget (hu : 0 < u) (ht : t < (d:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Scene d s l u,
      (∑ i, if chord P.o (P.x i) < 2 then frWeight t (P.z i) else 0) ≤ C * P.K := by
  let p := -2*(d:ℝ)+t
  let Q := (2:ℝ)^p * (2:ℝ)^d
  have hp : p ≤ 0 := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hQ1 : Q < 1 := by
    unfold Q
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by unfold p; linarith)
  have hs := summable_geometric_of_lt_one hQ hQ1
  have hsum : 0 ≤ ∑' k : ℕ, Q^k := tsum_nonneg (fun _ => by positivity)
  let B := (u+1)*(2:ℝ)^d
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*((∑' k : ℕ, Q^k)+1), by positivity, fun P => ?_⟩
  have hK : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1
  let v := fun i => 1 + chord P.o (P.x i)/P.h
  have hv i : 1 ≤ v i := le_add_of_nonneg_right (div_nonneg (chord_nn _ _) P.hc.1.le)
  choose m hlow hhigh using fun i => exists_nat_pow_near (hv i) (by norm_num : (1:ℝ) < 2)
  let S := univ.image m
  have hm : ∀ i ∈ univ, m i ∈ S := fun i hi => mem_image_of_mem m hi
  calc
    _ ≤ ∑ i, (v i)^p := by
      refine sum_le_sum fun i _ => ?_
      have hv' := zero_lt_one.trans_le (hv i)
      split_ifs with hi
      · refine Real.rpow_le_rpow_of_nonpos hv' ?_ hp
        unfold v
        rw [P.chord_site i hi]
        exact add_le_add_right (div_le_self (norm_nonneg _) (bias_one_le _ _)) _
      · positivity
    _ ≤ ∑ k ∈ S, (B*P.K)*Q^k := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_le_sum fun k _ => ?_
      let T := univ.filter fun i => m i = k
      let L := (2:ℝ)^(k+1)-1
      have hL : 1 ≤ L := by
        unfold L
        rw [pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
      have hcard : (T.card : ℝ) ≤ (u+1)*(L+1)^d*P.K := by
        have ht := coarse_mass hu.le hL P.hc P.ho
          (fun i => if m i = k then 1 else 0)
          (fun i => by split <;> norm_num) (fun i hi => by
            have he : m i = k := by simpa using hi
            have hi' := hhigh i
            rw [he] at hi'
            unfold v at hi'
            unfold L
            linarith)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at ht
        exact ht
      have hwt (i : Fin P.N) (hi : i ∈ T) : (v i)^p ≤ ((2:ℝ)^k)^p := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hp
        rw [← (mem_filter.mp hi).2]
        exact hlow i
      refine (sum_le_sum hwt).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ((2:ℝ)^k)^p)).trans_eq ?_
      unfold L B Q
      rw [sub_add_cancel, pow_succ, mul_pow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm (k:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_pow,
        pow_right_comm (2:ℝ) d k]
      ring
    _ = (B*P.K)*(∑ k ∈ S, Q^k) := (mul_sum _ _ _).symm
    _ ≤ (B*P.K)*((∑' k : ℕ, Q^k)+1) := by
      have hfin := hs.sum_le_tsum S (fun k _ => pow_nonneg hQ k)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange
variable {d : ℕ} {s l u t : ℝ}

private theorem bias_weight_le (htd : t < (d:ℝ)) (P : Scene d s l u) (z : Flat d) :
    frWeight t z * (bias P.h z)^d ≤ 2^d * (frWeight t z + P.h^d) := by
  have hh := P.hc.1
  have hw : 0 ≤ frWeight t z := by unfold frWeight; positivity
  have hb := bias_positive P.h z
  rcases le_total (P.h * ‖z‖) 1 with hsmall | hlarge
  · have h := pow_le_pow_left₀ hb.le (show bias P.h z ≤ 2 by linarith [P.bias_upper z]) d
    calc
      _ ≤ frWeight t z * 2^d := mul_le_mul_of_nonneg_left h hw
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have h : bias P.h z ≤ 2 * P.h * (1+‖z‖) := by linarith [P.bias_upper z]
    have hpow : frWeight t z * (1+‖z‖)^d ≤ 1 := by
      unfold frWeight
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : 0 < 1+‖z‖)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
    calc
      _ ≤ frWeight t z * (2*P.h*(1+‖z‖))^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h d) hw
      _ = 2^d * P.h^d * (frWeight t z * (1+‖z‖)^d) := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2^d * P.h^d := mul_le_of_le_one_right (by positivity) hpow
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) (by positivity)

/-- Beyond chart scale 1/h the weighted cost per point is still
at most a constant times h^d, even with the chart dilation. -/
theorem bias_mass (htd : t < (d:ℝ)) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Scene d s l u,
      (∑ i, if chord P.o (P.x i) < 2 then frWeight t (P.z i) * (bias P.h (P.z i))^d
        else 0) ≤ C * P.K := by
  obtain ⟨C,hC,hw⟩ := weight_budget (s := s) (l := l) hu htd
  refine ⟨2^d * (C+1), by positivity, fun P => ?_⟩
  have hh := P.hc.1
  let w := fun i => if chord P.o (P.x i) < 2 then frWeight t (P.z i) else 0
  calc
    _ ≤ ∑ i, 2^d * (w i + P.h^d) := by
      refine sum_le_sum fun i _ => ?_
      unfold w
      split
      · exact bias_weight_le htd P (P.z i)
      · positivity
    _ = 2^d * ((∑ i, w i) + P.K) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ ≤ 2^d * (C * P.K + P.K) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (hw P) _) (by positivity)
    _ = _ := by ring

end PotentialRange
end

/-!
A single integrable majorant for all singular sites, with explicit gain in the
truncation radius. Truncate in the flat chart at δ times the bias of the site.
The pole contributes nothing to the majorant.
-/

noncomputable section

open Finset MeasureTheory Metric

namespace PotentialRange
namespace Spikes

variable {d : ℕ} {s l u t δ : ℝ}

private def unit (t : ℝ) : Flat d → ℝ :=
  (ball (0 : Flat d) 1).indicator (fun v => ‖v‖ ^ (-t))

private theorem unit_nn (t : ℝ) (v : Flat d) : 0 ≤ unit t v :=
  Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) v

private theorem unit_integrable (hd : 2 ≤ d) (htd : t < (d:ℝ)) :
    Integrable (unit t : Flat d → ℝ) := by
  unfold unit
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := t) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]
    omega
  · rw [finrank_euclideanSpace_fin]
    exact htd
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  · exact (by fun_prop : Measurable (fun v : Flat d => ‖v‖ ^ (-t))).aestronglyMeasurable

private theorem rescale {r : ℝ} (hr : 0 < r) (w : Flat d) :
    (∫ z, unit t (r⁻¹ • (z-w))) = r^d * ∫ z : Flat d, unit t z := by
  have h := integral_sub_right_eq_self (μ := volume) (fun z : Flat d => unit t (r⁻¹ • z)) w
  rw [h, Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

private def factor (d : ℕ) (t : ℝ) := (1/2 : ℝ) ^ (-2*(d:ℝ)+t)

private theorem factor_nn (d : ℕ) (t : ℝ) : 0 ≤ factor d t :=
  Real.rpow_nonneg (by norm_num) _

private theorem weight_nn (t : ℝ) (z : Flat d) : 0 ≤ frWeight t z :=
  Real.rpow_nonneg (by positivity) _

private def single (t δ : ℝ) (P : Scene d s l u) (i : Fin P.N) (z : Flat d) : ℝ :=
  if chord P.o (P.x i) < 2 then
    factor d t * frWeight t (P.z i) *
      (δ^(-t) * unit t ((δ * bias P.h (P.z i))⁻¹ • (z - P.z i)))
  else 0

private theorem single_nn (t : ℝ) (hδ : 0 < δ) (P : Scene d s l u) (i : Fin P.N)
    (z : Flat d) : 0 ≤ single t δ P i z := by
  unfold single
  split
  · exact mul_nonneg (mul_nonneg (factor_nn _ _) (weight_nn _ _))
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (unit_nn _ _))
  · exact le_rfl

private theorem single_integrable (hd : 2 ≤ d) (htd : t < (d:ℝ)) (hδ : 0 < δ)
    (P : Scene d s l u) (i : Fin P.N) : Integrable (fun z => single t δ P i z) := by
  by_cases hi : chord P.o (P.x i) < 2
  · have hi' := (unit_integrable hd htd).comp_smul
      (inv_ne_zero (mul_pos hδ (bias_positive P.h (P.z i))).ne')
    simp only [single, ite_eq_left hi]
    exact ((hi'.comp_sub_right (P.z i)).const_mul (δ^(-t))).const_mul _
  · simp [single, hi]

private theorem single_integral (t : ℝ) (hδ : 0 < δ) (P : Scene d s l u) (i : Fin P.N) :
    (∫ z, single t δ P i z) =
      factor d t * (∫ z : Flat d, unit t z) * δ^((d:ℝ)-t) *
        (if chord P.o (P.x i) < 2 then frWeight t (P.z i) * bias P.h (P.z i)^d else 0) := by
  by_cases hi : chord P.o (P.x i) < 2
  · simp only [single, ite_eq_left hi, integral_const_mul]
    rw [rescale (mul_pos hδ (bias_positive P.h (P.z i))), mul_pow,
      Real.rpow_sub hδ, Real.rpow_natCast, Real.rpow_neg hδ.le]
    ring
  · simp [single, hi]

private theorem weight_compare (htd : t < (d:ℝ)) (hδ' : δ ≤ 1/2)
    (P : Scene d s l u) (w z : Flat d) (hz : ‖z-w‖ < δ * bias P.h w) :
    frWeight t z ≤ factor d t * frWeight t w := by
  have hb := (P.bias_upper w).trans
    (add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) P.hh) _)
  have hdist := (hz.trans_le (mul_le_mul_of_nonneg_right hδ' (bias_positive P.h w).le)).trans_le
    (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hw := norm_sub_le z (z-w)
  rw [sub_sub_cancel] at hw
  have h : (1/2 : ℝ) * (1 + ‖w‖) ≤ 1 + ‖z‖ := by linarith
  have hs : -2*(d:ℝ)+t ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold frWeight factor
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h hs

private theorem single_bound (ht : 0 < t) (htd : t < (d:ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (P : Scene d s l u) (z : Flat d) (i : Fin P.N) :
    frWeight t z * (bias P.h z * (chord (P.chart.act z) (P.x i) / P.h))^(-t) ≤
      frWeight t z * δ^(-t) + single t δ P i z := by
  let q := bias P.h z * (chord (P.chart.act z) (P.x i) / P.h)
  by_cases hq : δ ≤ q
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hq (neg_nonpos.mpr ht.le))
        (weight_nn _ _)) (single_nn t hδ P i z)
  have hb := bias_positive P.h z
  have hh := P.hc.1
  have hi : chord P.o (P.x i) < 2 := by
    by_contra h
    have hp := (chord_upper P.ho (P.hb.1.1 i)).antisymm (le_of_not_gt h)
    have he : q = 2 / P.h := by
      unfold q
      rw [P.chart.pole _ (P.hb.1.1 i) hp z]
      field_simp
    apply hq
    rw [he, le_div_iff₀ hh]
    exact (mul_le_of_le_one_right hδ.le P.hh).trans (by linarith)
  have hb' := bias_positive P.h (P.z i)
  have hq' : q = ‖z - P.z i‖ / bias P.h (P.z i) := by
    unfold q
    rw [← P.lift i hi, P.chart.scaled]
    field_simp
  have hz : ‖z - P.z i‖ < δ * bias P.h (P.z i) :=
    (div_lt_iff₀ hb').mp (hq' ▸ lt_of_not_ge hq)
  let r := δ * bias P.h (P.z i)
  have hr : 0 < r := mul_pos hδ hb'
  have hn : ‖r⁻¹ • (z - P.z i)‖ = r⁻¹ * ‖z - P.z i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hm : r⁻¹ • (z - P.z i) ∈ ball (0 : Flat d) 1 := by
    rw [mem_ball_zero_iff, hn, inv_mul_lt_iff₀ hr, mul_one]
    exact hz
  have he : q = δ * ‖r⁻¹ • (z - P.z i)‖ := by
    rw [hq', hn]
    unfold r
    field_simp
  refine le_add_of_nonneg_of_le
    (mul_nonneg (weight_nn _ _) (Real.rpow_nonneg hδ.le _)) ?_
  change frWeight t z * q^(-t) ≤ _
  rw [single, ite_eq_left hi, unit, Set.indicator_of_mem hm, he,
    Real.mul_rpow hδ.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (weight_compare htd hδ' P _ _ hz)
    (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (norm_nonneg _) _))

end Spikes

open Spikes in
theorem spike_bound {d : ℕ} {s l u t : ℝ} (hd : 2 ≤ d) (ht : 0 < t) (htd : t < (d:ℝ))
    (hu : 0 < u) : ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∀ P : Scene d s l u, ∃ R : Flat d → ℝ, Integrable R ∧
      (∫ z, R z) ≤ D * δ^((d:ℝ)-t) * P.K ∧ ∀ z (i : Fin P.N),
        frWeight t z * (bias P.h z * (chord (P.chart.act z) (P.x i) / P.h))^(-t) ≤
          frWeight t z * δ^(-t) + R z := by
  obtain ⟨C, hC, hmass⟩ := bias_mass (s := s) (l := l) htd hu
  let B := factor d t * (∫ z : Flat d, unit t z)
  have hB : 0 ≤ B := mul_nonneg (factor_nn _ _) (integral_nonneg (unit_nn t))
  refine ⟨B*C+1, by positivity, ?_⟩
  intro δ hδ hδ' P
  have hi (i : Fin P.N) (_ : i ∈ univ) := single_integrable hd htd hδ P i
  refine ⟨fun z => ∑ i, single t δ P i z, integrable_finsetSum univ hi, ?_, ?_⟩
  · have hK : 0 ≤ P.K := zero_le_one.trans P.hc.2.2.1
    rw [integral_finsetSum univ hi]
    simp only [single_integral t hδ, ← Finset.mul_sum]
    calc
      _ ≤ B * δ^((d:ℝ)-t) * (C * P.K) :=
        mul_le_mul_of_nonneg_left (hmass P) (by change 0 ≤ B * _; positivity)
      _ = B*C * δ^((d:ℝ)-t) * P.K := by ring
      _ ≤ _ := by gcongr; linarith
  · intro z i
    refine (single_bound ht htd hδ hδ' P z i).trans ?_
    exact add_le_add_right (single_le_sum (f := fun k => single t δ P k z)
      (fun k _ => single_nn t hδ P k z) (mem_univ i)) _

end PotentialRange

end

noncomputable section
open Finset
namespace PotentialRange
variable {d : ℕ} {s l u L C : ℝ}

private theorem near_point_budget (s : ℝ) {r T : ℝ} (hr : 0 ≤ r) (ht : r ≤ T) :
    r^(-s) + max 0 (kernel s r) ≤
      2 * kernel s r + (1 + 3*(penalty s T + penalty s 0)) := by
  have hb := kernel_bound s (hr.trans ht) (le_refl 0) hr (by simpa using ht)
  have hp := penalty_nonneg s (hr.trans ht)
  have hq := penalty_nonneg s (le_refl 0)
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hk : kernel s r = r^(-s) := by simp [kernel, hs]
    rw [hk, max_eq_right (Real.rpow_nonneg hr (-s))]
    linarith
  · rw [neg_zero, Real.rpow_zero]
    rcases le_total 0 (kernel 0 r) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · have hk : kernel s r = -(r^(-s)) := by simp [kernel, hs.ne, hs.not_gt]
    rw [max_eq_left (hk.trans_le (neg_nonpos.mpr (Real.rpow_nonneg hr _)))]
    linarith

/-- The power controlling oscillation and the positive part of the kernel
have a common bound at each particle. The wider cutoff permits moving the
center by up to 32 scaled units. -/
theorem neighbor_budget (hu : 0 < u) (hL : 1 ≤ L) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ P : Scene d s l u, ∀ i : Fin P.N,
      |rayField s P.h L P.a P.x (P.x i) (P.x i)| ≤ C * budget s P.h L d P.N P.o (P.x i) →
      (∑ j ∈ closeSites P.x (P.x i) P.h (L+1), ((chord (P.x i) (P.x j)/P.h)^(-s) +
        max 0 (kernel s (chord (P.x i) (P.x j)/P.h)))) ≤
        A * budget s P.h L d P.N P.o (P.x i) := by
  let T := 32*(L+1)
  let B := 3 + 3*(penalty s T + penalty s 0)
  let U := (u+1)*(T+1)^d
  have hT : 1 ≤ T := by unfold T; linarith
  have ht := zero_le_one.trans hT
  have hB : 0 < B := by
    unfold B
    linarith [penalty_nonneg s ht, penalty_nonneg s (le_refl 0)]
  have hU : 0 < U := by unfold U; positivity
  refine ⟨2*(1+C) + U*B, by positivity, fun P i hi => ?_⟩
  let r := fun j => chord (P.x i) (P.x j)/P.h
  let V := budget s P.h L d P.N P.o (P.x i)
  let I := closeSites P.x (P.x i) P.h (L+1)
  have hj (j) : j ∈ I ↔ r j ≤ T := by simp [I, closeSites, T, r]
  have hcard : (I.card : ℝ) ≤ U * V := by
    have hcard' := coarse_mass hu.le hT P.hc (P.hb.1.1 i)
      (fun j => if r j ≤ T then 1 else 0)
      (fun j => by split <;> norm_num)
      (fun j hj => by simpa [r] using hj)
    have he : (∑ j, if r j ≤ T then (1:ℝ) else 0) = I.card := by
      rw [← sum_filter, show univ.filter (fun j => r j ≤ T) = I by rfl]
      simp
    rw [he] at hcard'
    exact hcard'.trans (mul_le_mul_of_nonneg_left
      (base_le_budget s hL P.hc.1 P.o (P.x i)) hU.le)
  have hsum : (∑ j ∈ I, if r j ≤ 32*L then kernel s (r j) else 0) ≤ (1+C)*V := by
    have he : I.filter (fun j => r j ≤ 32*L) = closeSites P.x (P.x i) P.h L := by
      ext j
      rw [mem_filter, hj]
      simp only [closeSites, mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp (by unfold T r; intro; linarith)
    rw [← sum_filter, he]
    have ha := P.ha.1 i
    rw [scaled_at_site, field_split P.x (P.x i) _ _ _ _ L] at ha
    have hp : penalty s (chord P.o (P.x i)/P.h) ≤ V := by
      apply penalty_in_window s P.hc.1
      rw [chord_self, zero_div]
      linarith
    dsimp [r,V] at *
    linarith only [ha, hp, (abs_le.mp hi).1]
  calc
    _ ≤ ∑ j ∈ I, (2 * (if r j ≤ 32*L then kernel s (r j) else 0) + B) := by
      refine sum_le_sum fun j hj' => ?_
      change (r j)^(-s) + max 0 (kernel s (r j)) ≤ _
      have h := near_point_budget s (div_nonneg (chord_nn _ _) P.hc.1.le) ((hj j).mp hj')
      unfold B
      split
      · linarith
      · linarith [far_kernel_le s (show 1 ≤ r j by linarith)]
    _ ≤ 2 * ((1+C)*V) + U*V*B := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num))
        (mul_le_mul_of_nonneg_right hcard hB.le)
    _ = _ := by unfold V; ring

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange.Clip
variable {d : ℕ} {s l u L : ℝ}

theorem kpos (P : Scene d s l u) : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1

private theorem compare_kernel {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q)
    (hr' : 0 ≤ s → 0 < r) (h : r ≤ 2*q) :
    kernel s q ≤ (2^s + 1) * (r^(-s) + max 0 (kernel s r)) := by
  have hp := Real.rpow_nonneg hr (-s)
  have hv : 0 ≤ max 0 (kernel s r) := le_max_left _ _
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hq' := Real.rpow_le_rpow_of_nonpos (half_pos (hr' hs.le))
      (show r/2 ≤ q by linarith) (neg_nonpos.mpr hs.le)
    rw [Real.div_rpow hr (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm] at hq'
    refine le_trans (b := (2:ℝ)^s * r^(-s)) ?_ ?_
    · simpa only [kernel, ite_eq_left hs] using hq'
    · exact mul_le_mul (by linarith) (by linarith) hp (by positivity)
  · have hu := Real.log_le_log (hr' le_rfl) h
    rw [Real.log_mul (by norm_num) hq.ne'] at hu
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    simp only [kernel, lt_self_iff_false, ite_false, ite_true, neg_zero, Real.rpow_zero]
    linarith [le_max_right (0:ℝ) (-Real.log r), le_max_left (0:ℝ) (-Real.log r)]
  · refine le_trans (b := 0) ?_ (mul_nonneg (by positivity) (add_nonneg hp hv))
    simp only [kernel, ite_eq_right hs.not_gt, ite_eq_right hs.ne]
    exact neg_nonpos.mpr (Real.rpow_nonneg hq.le _)

private theorem shift_budget (hs : -2 < s) (hL : 1 ≤ L) (P : Scene d s l u)
    (y w : Point d) (h : chord y w / P.h ≤ 2) :
    budget s P.h L d P.N P.o w ≤ 16 * budget s P.h L d P.N P.o y := by
  have hh := P.hc.1
  have hy := div_nonneg (chord_nn P.o y) hh.le
  have hw := div_nonneg (chord_nn P.o w) hh.le
  let r := L + chord P.o y / P.h
  have hr : 0 ≤ r := by unfold r; linarith
  have h₁ := penalty_le s (show 0 ≤ L + chord P.o w / P.h by linarith)
    (show L + chord P.o w / P.h ≤ 2*(2*r) by
      unfold r; linarith [scale_triangle P.o y w hh])
  change P.K + _ ≤ 16 * (P.K + penalty s r)
  linarith only [h₁, penalty_twice hs hr,
    penalty_twice hs (show 0 ≤ 2*r by positivity), kpos P]

private theorem nearest_sum (hL : 1 ≤ L) (P : Scene d s l u) (y : Point d)
    (havoid : ∀ i, y ≠ P.x i) (i : Fin P.N) (hi : chord y (P.x i)/P.h ≤ 2)
    (hmin : ∀ j, chord y (P.x i)/P.h ≤ chord y (P.x j)/P.h) :
    (∑ j ∈ closeSites P.x y P.h L, kernel s (chord y (P.x j)/P.h)) ≤
      (2^s+1)*(∑ j ∈ closeSites P.x (P.x i) P.h (L+1),
        ((chord (P.x i) (P.x j)/P.h)^(-s) +
          max 0 (kernel s (chord (P.x i) (P.x j)/P.h)))) +
        max 0 (kernel s (chord y (P.x i)/P.h)) := by
  let r := fun j => chord (P.x i) (P.x j)/P.h
  let q := fun j => chord y (P.x j)/P.h
  let b := fun j => (r j)^(-s) + max 0 (kernel s (r j))
  let S := closeSites P.x y P.h L
  let T := closeSites P.x (P.x i) P.h (L+1)
  have hh := P.hc.1
  have hr (j) : 0 ≤ r j := div_nonneg (chord_nn _ _) hh.le
  have hb (j) : 0 ≤ b j := add_nonneg (Real.rpow_nonneg (hr j) _) (le_max_left _ _)
  have htri (j) : r j ≤ chord y (P.x i)/P.h + chord y (P.x j)/P.h := by
    simpa only [chord_symm (P.x i) y] using scale_triangle (P.x i) y (P.x j) hh
  have hst : S ⊆ T := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by
      change r j ≤ 32*(L+1)
      linarith only [htri j, hi, (mem_filter.mp hj).2]⟩
  have himem : i ∈ S := mem_filter.mpr ⟨mem_univ _, by linarith⟩
  calc
    _ ≤ ∑ j ∈ S, ((2^s+1) * b j + if j = i then max 0 (kernel s (q i)) else 0) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact (le_max_right _ _).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (hb i)))
      · rw [ite_eq_right hji, add_zero]
        exact compare_kernel (hr j) (div_pos (chord_pos (havoid j)) hh)
          (fun hp => div_pos (chord_pos ((P.hb.1.2 hp).ne (Ne.symm hji))) hh)
          (by linarith only [htri j, hmin j])
    _ = (2^s+1) * (∑ j ∈ S, b j) + max 0 (kernel s (q i)) := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left himem]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hst (fun j _ _ => hb j)) (by positivity)) _

/-- All short-range terms except the nearest one are controlled by a
single anchored neighbor bound. -/
theorem point_bound (hs : -2 < s) (hl : 0 < l) (hu : 0 < u)
    (transport : CapTransport d s l u) :
    ∃ h₀ L M : ℝ, 0 < h₀ ∧ 1 ≤ L ∧ 0 < M ∧
    ∀ P : Scene d s l u, P.h ≤ h₀ → ∀ y, sphere y → (∀ i, y ≠ P.x i) →
      ∃ i, total s P.h P.x y - P.a ≤
        M * budget s P.h L d P.N P.o y + max 0 (kernel s (chord y (P.x i)/P.h)) := by
  obtain ⟨h₀,L,C,hh,hL,hC,ht⟩ := transport
  obtain ⟨A,hA,ha⟩ := neighbor_budget (d := d) (s := s) (l := l) hu hL hC
  refine ⟨h₀,L,C+(2^s+1)*A*16,hh,hL,by positivity,?_⟩
  intro P hp y hy havoid
  have hf := ht P.hn P.hb P.hc hp P.ho P.ha
  obtain ⟨j,hj⟩ := nearest_coarse P.hc hl (by linarith [P.hh]) hy
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => chord y (P.x j)/P.h)
    ⟨j,mem_univ _⟩
  have hi' := (hi j (mem_univ _)).trans hj
  refine ⟨i,?_⟩
  rw [field_split P.x y y s P.a P.h L]
  have ht' := (ha P i (hf _ (P.hb.1.1 i)).1).trans
    (mul_le_mul_of_nonneg_left (shift_budget hs hL P y (P.x i) hi') hA.le)
  have hpoints := nearest_sum hL P y havoid i hi' (fun k => hi k (mem_univ _))
  linarith only [(abs_le.mp (hf y hy).1).2, hpoints,
    mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2^s+1 by positivity)]

end PotentialRange.Clip
end

noncomputable section
namespace PotentialRange.Clip
variable {d : ℕ} {s l u L M t : ℝ}

def drift (s M h : ℝ) (z : Flat d) : ℝ :=
  max 0 ((frWeight s z * (bias h z)^(-s) - frWeight s z) * M)

def gap (M : ℝ) (P : Scene d s l u) (z : Flat d) : ℝ :=
  frWeight s z * |P.W z - P.clip M z|

theorem weight_pos (s : ℝ) (z : Flat d) : 0 < frWeight s z := by
  unfold frWeight
  positivity

private theorem shift_weight (hst : s ≤ t) (P : Scene d s l u) (z : Flat d) :
    frWeight s z * (bias P.h z)^(t-s) ≤ frWeight t z := by
  have hb := bias_positive P.h z
  have hu : bias P.h z ≤ 1 + ‖z‖ := (P.bias_upper z).trans
    (add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) P.hh) 1)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb.le hu (sub_nonneg.mpr hst)) (weight_pos s z).le).trans_eq ?_
  unfold frWeight
  rw [← Real.rpow_add (by positivity : 0 < 1+‖z‖)]
  congr 1
  ring

theorem basic_weight (ht : 0 ≤ t) (hst : s ≤ t) (P : Scene d s l u) (z : Flat d) :
    frWeight s z * (bias P.h z)^(-s) ≤ frWeight t z := by
  refine le_trans ?_ (shift_weight hst P z)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (bias_one_le _ _) (by linarith)) (weight_pos _ _).le

private theorem kernel_pow (ht : 1 ≤ t) (hst : s ≤ t) {r : ℝ} (hr : 0 < r) :
    max 0 (kernel s r) ≤ 1 + r^(-t) := by
  refine max_le (by positivity) ?_
  rcases le_total 1 r with h | h
  · exact (far_kernel_le s h).trans (le_add_of_nonneg_right (by positivity))
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · simp only [kernel, ite_eq_left hs]
    exact (Real.rpow_le_rpow_of_exponent_ge hr h (neg_le_neg hst)).trans
      (le_add_of_nonneg_left zero_le_one)
  · simp only [kernel, lt_self_iff_false, ite_false, ite_true]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hlog
    have hpow := Real.rpow_le_rpow_of_exponent_ge hr h (neg_le_neg ht)
    rw [Real.rpow_neg_one] at hpow
    linarith
  · simp only [kernel, ite_eq_right hs.not_gt, ite_eq_right hs.ne]
    exact (neg_nonpos.mpr (Real.rpow_nonneg hr.le _)).trans (by positivity)

private theorem weight_kernel (ht : 1 ≤ t) (hst : s ≤ t)
    (P : Scene d s l u) (z : Flat d) {r : ℝ} (hr : 0 < r) :
    frWeight s z * (bias P.h z)^(-s) * max 0 (kernel s r) ≤
      frWeight t z + frWeight t z * (bias P.h z * r)^(-t) := by
  have hb := bias_positive P.h z
  have hw := weight_pos s z
  refine (mul_le_mul_of_nonneg_left (kernel_pow ht hst hr) (by positivity :
    0 ≤ frWeight s z * (bias P.h z)^(-s))).trans ?_
  rw [mul_add, mul_one]
  refine add_le_add (basic_weight (zero_le_one.trans ht) hst P z) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shift_weight hst P z) (by positivity))
  rw [Real.mul_rpow hb.le hr.le, ← mul_assoc, mul_assoc (frWeight s z) ((bias P.h z)^(t-s)),
    ← Real.rpow_add hb, show t-s + -t = -s by ring]

private theorem penalty_power (hL : 1 ≤ L) (ht : 1 ≤ t) (hst : -s ≤ t) {r a : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hra : r ≤ a) :
    penalty s (L+r) ≤ (2*L)^t * (1+a)^t := by
  have hL' := zero_lt_one.trans_le hL
  rw [← Real.mul_rpow (by positivity : 0 ≤ 2*L) (by positivity : 0 ≤ 1+a)]
  have hx : 2*(L+r) ≤ 2*L*(1+a) := by nlinarith
  have hy : 1 ≤ 2*L*(1+a) := by linarith
  rcases lt_trichotomy 0 s with hp | rfl | hn
  · simp only [penalty, ite_eq_left hp]
    positivity
  · simp only [penalty, lt_self_iff_false, ite_false, ite_true]
    exact (show L+r ≤ 2*L*(1+a) by linarith).trans (Real.self_le_rpow_of_one_le hy ht)
  · simp only [penalty, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
    exact (Real.rpow_le_rpow (by positivity) hx (by linarith : 0 ≤ -s)).trans
      (Real.rpow_le_rpow_of_exponent_le hy hst)

private theorem weight_penalty (hL : 1 ≤ L) (ht : 1 ≤ t) (hnt : -s ≤ t)
    (P : Scene d s l u) (z : Flat d) :
    frWeight s z * (bias P.h z)^(-s) *
      penalty s (L + chord P.o (P.chart.act z)/P.h) ≤ (2*L)^t * frWeight t z := by
  have hh := P.hc.1
  have hL0 := zero_lt_one.trans_le hL
  have hw := weight_pos t z
  rcases lt_or_ge 0 s with hp | hn
  · simp only [penalty, ite_eq_left hp, mul_zero]
    positivity
  have hr := div_nonneg (chord_nn P.o (P.chart.act z)) hh.le
  have hu : chord P.o (P.chart.act z)/P.h ≤ ‖z‖ := by
    rw [P.chart.center_scaled]
    exact div_le_self (norm_nonneg _) (bias_one_le _ _)
  have hbase := basic_weight le_rfl hn P z
  refine (mul_le_mul hbase (penalty_power hL ht hnt hr (norm_nonneg _) hu)
    (penalty_nonneg _ (by positivity)) (weight_pos _ _).le).trans_eq ?_
  rw [mul_left_comm]
  unfold frWeight
  rw [← Real.rpow_add (by positivity : 0 < 1+‖z‖), add_zero]

private theorem clip_abs {α x B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hlo : -B ≤ α*x) (hhi : α*x ≤ α*M + B) :
    α * |x - max 0 (min M x)| ≤ B := by
  rcases le_total x 0 with h | h
  · rw [min_eq_right (h.trans hM.le), max_eq_left h, sub_zero, abs_of_nonpos h, mul_neg]
    linarith
  rcases le_total x M with hr | hr
  · rw [min_eq_right hr, max_eq_right h, sub_self, abs_zero, mul_zero]
    exact hB
  · rw [min_eq_left hr, max_eq_right hM.le, abs_of_nonneg (sub_nonneg.mpr hr), mul_sub]
    linarith

private theorem clip_arith {α x K Y V T B Z Q S : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hS : 0 ≤ S)
    (he : α*x = Y*T/K) (hlo : -V ≤ T) (hhi : T ≤ M*(K+V)+Q)
    (hv : Y*V ≤ B*Z) (hq : Y*Q ≤ Z+S) :
    α * |x - max 0 (min M x)| ≤
      max 0 ((Y-α)*M) + (((M+1)*B+1)*Z + S)/K := by
  apply clip_abs hM (by positivity)
  · rw [he, le_div_iff₀ hK, neg_mul, add_mul, div_mul_cancel₀ _ hK.ne']
    linarith only [mul_le_mul_of_nonneg_left hlo hY, hv, hS, hZ,
      mul_nonneg hM.le (mul_nonneg hB hZ), mul_nonneg (le_max_left 0 ((Y-α)*M)) hK.le]
  · rw [he, div_le_iff₀ hK, add_mul, add_mul, div_mul_cancel₀ _ hK.ne']
    linarith only [mul_le_mul_of_nonneg_left hhi hY, hq, mul_nonneg hB hZ,
      mul_le_mul_of_nonneg_left hv hM.le,
      mul_le_mul_of_nonneg_right (le_max_right 0 ((Y-α)*M)) hK.le]

def factor (M L t : ℝ) : ℝ := (M+1)*(2*L)^t+1

theorem gap_bound (hL : 1 ≤ L) (hM : 0 < M) (ht : 1 ≤ t) (hst : s ≤ t)
    (hnt : -s ≤ t) (P : Scene d s l u) (z : Flat d)
    (havoid : ∀ i, P.chart.act z ≠ P.x i) (i : Fin P.N)
    (hi : total s P.h P.x (P.chart.act z) - P.a ≤
      M * budget s P.h L d P.N P.o (P.chart.act z) +
        max 0 (kernel s (chord (P.chart.act z) (P.x i)/P.h))) :
    gap M P z ≤ drift s M P.h z +
      (factor M L t * frWeight t z +
        frWeight t z * (bias P.h z * (chord (P.chart.act z) (P.x i)/P.h))^(-t))/P.K := by
  let r := chord (P.chart.act z) (P.x i)/P.h
  have hr : 0 < r := div_pos (chord_pos (havoid i)) P.hc.1
  have hb := bias_positive P.h z
  have hL' := zero_lt_one.trans_le hL
  have hw := weight_pos s z
  have hw' := weight_pos t z
  have hlo := P.ha.2 _ (P.chart.unit z) (fun _ => havoid)
  have hx := penalty_le s (div_nonneg (chord_nn P.o (P.chart.act z)) P.hc.1.le)
    (le_add_of_nonneg_left hL'.le)
  have hlo' := (neg_le_neg hx).trans hlo
  have he : frWeight s z * P.W z =
      (frWeight s z * (bias P.h z)^(-s)) *
        (total s P.h P.x (P.chart.act z) - P.a) / P.K := by
    unfold Scene.W Scene.F
    ring
  exact clip_arith hM (kpos P) (by positivity) (by positivity)
    hw'.le (by positivity) he hlo' hi (weight_penalty hL ht hnt P z)
    (weight_kernel ht hst P z hr)

end PotentialRange.Clip
end

noncomputable section
open Filter Topology MeasureTheory
namespace PotentialRange
namespace Clip
variable {d : ℕ} {s l u L M t : ℝ}

private theorem weight_integrable (htd : t < (d:ℝ)) :
    Integrable (frWeight t : Flat d → ℝ) := by
  unfold frWeight
  rw [show -2*(d:ℝ)+t = -(2*(d:ℝ)-t) by ring]
  apply integrable_one_add_norm
  rw [finrank_euclideanSpace_fin]
  linarith

private theorem gap_measurable (M : ℝ) (P : Scene d s l u) : Measurable (gap M P) := by
  have hw := P.measurableW
  unfold gap Scene.clip frWeight
  fun_prop

private theorem gap_nonneg (M : ℝ) (P : Scene d s l u) (z : Flat d) : 0 ≤ gap M P z :=
  mul_nonneg (weight_pos s z).le (abs_nonneg _)

private theorem drift_measurable (s M h : ℝ) :
    Measurable (drift s M h : Flat d → ℝ) := by
  unfold drift frWeight bias
  fun_prop

private theorem drift_le (hM : 0 < M) (ht : 0 ≤ t) (hst : s ≤ t)
    (P : Scene d s l u) (z : Flat d) :
    ‖drift s M P.h z‖ ≤ frWeight t z * M := by
  unfold drift
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg (weight_pos _ _).le hM.le) ?_
  exact mul_le_mul_of_nonneg_right
    ((sub_le_self _ (weight_pos _ _).le).trans (basic_weight ht hst P z)) hM.le

private theorem drift_tendsto (hM : 0 < M) (ht : 0 ≤ t) (hst : s ≤ t)
    (htd : t < (d:ℝ)) (P : ℕ → Scene d s l u) (hp : Crash P) :
    Tendsto (fun n => ∫ z : Flat d, drift s M (P n).h z) atTop (𝓝 0) := by
  have hpt (z : Flat d) : Tendsto (fun n => drift s M (P n).h z) atTop (𝓝 0) := by
    have hb : ContinuousAt (fun h => bias h z) 0 := by unfold bias; fun_prop
    have hu := hb.rpow_const (p := -s) (Or.inl (bias_positive 0 z).ne')
    have hc : ContinuousAt (fun h => drift s M h z) 0 :=
      continuousAt_const.max
        (((continuousAt_const.mul hu).sub continuousAt_const).mul continuousAt_const)
    simpa [Function.comp_def, drift, bias] using hc.tendsto.comp hp.1
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun n => (drift s M (P n).h : Flat d → ℝ)) (f := fun _ => (0:ℝ))
    (fun z => frWeight t z * M)
    (fun _ => (drift_measurable _ _ _).aestronglyMeasurable)
    ((weight_integrable htd).mul_const M)
    (fun n => Eventually.of_forall (drift_le hM ht hst (P n))) (Eventually.of_forall hpt)

private theorem integrated_bound (hd : 2 ≤ d) (hL : 1 ≤ L) (hM : 0 < M)
    (ht : 1 ≤ t) (hst : s ≤ t) (hnt : -s ≤ t) (htd : t < (d:ℝ))
    (P : Scene d s l u)
    (hpoint : ∀ y, sphere y → (∀ i, y ≠ P.x i) →
      ∃ i, total s P.h P.x y - P.a ≤ M * budget s P.h L d P.N P.o y +
        max 0 (kernel s (chord y (P.x i)/P.h)))
    {D δ : ℝ} (R : Flat d → ℝ) (hR : Integrable R)
    (hint : (∫ z, R z) ≤ D * δ^((d:ℝ)-t) * P.K)
    (hsp : ∀ z (i : Fin P.N),
      frWeight t z * (bias P.h z * (chord (P.chart.act z) (P.x i) / P.h))^(-t) ≤
        frWeight t z * δ^(-t) + R z) :
    Integrable (gap M P) ∧
    (∫ z, gap M P z) ≤ (∫ z : Flat d, drift s M P.h z) +
      ((factor M L t + δ^(-t)) * (∫ z : Flat d, frWeight t z))/P.K + D * δ^((d:ℝ)-t) := by
  let B := factor M L t + δ^(-t)
  let F := fun z => drift s M P.h z + (B * frWeight t z + R z)/P.K
  have hk := kpos P
  have ht0 := zero_le_one.trans ht
  have hf : Integrable (drift s M P.h : Flat d → ℝ) :=
    ((weight_integrable htd).mul_const M).mono'
      (drift_measurable _ _ _).aestronglyMeasurable
      (Eventually.of_forall (drift_le hM ht0 hst P))
  have hw := (weight_integrable htd).const_mul B
  have hwR : Integrable (fun z => B * frWeight t z + R z) := hw.add hR
  have hF : Integrable F := hf.add (hwR.div_const P.K)
  have hdom : ∀ᵐ z, gap M P z ≤ F z := by
    filter_upwards [P.ae_avoid hd] with z hz
    obtain ⟨i,hi⟩ := hpoint _ (P.chart.unit z) hz
    refine (gap_bound hL hM ht hst hnt P z hz i hi).trans ?_
    exact add_le_add_right (div_le_div_of_nonneg_right
      (by unfold B; linarith only [hsp z i]) hk.le) _
  have hi : Integrable (gap M P) := hF.mono' (gap_measurable M P).aestronglyMeasurable (by
    filter_upwards [hdom] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (gap_nonneg M P z)])
  refine ⟨hi,(integral_mono_ae hi hF hdom).trans ?_⟩
  unfold F
  rw [integral_add hf (hwR.div_const P.K), integral_div, integral_add hw hR,
    integral_const_mul, add_div, ← add_assoc]
  exact add_le_add_right ((div_le_iff₀ hk).mpr hint) _

private theorem small_radius {D p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ D * δ^p < b := by
  have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hδ : Tendsto (fun δ : ℝ => D * δ^p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (h.rpow_const_nhds_zero hp).const_mul D
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1/2 :=
    h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  exact (hpos.and (hsmall.and (hδ.eventually (gt_mem_nhds hb)))).exists

end Clip
open Clip

/-- The regular part contributes only a vanishing chart correction. A fixed
radius around the nearest singularity contributes O(δ^(d-t)) uniformly in
the scene, and the complementary term carries a factor 1/K. -/
theorem clip_limit {d : ℕ} {s l u : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hsd : s < (d:ℝ)) (hl : 0 < l) (hu : 0 < u)
    (transport : CapTransport d s l u) : ClipLimit d s l u := by
  let t := max 1 (max s (-s))
  have ht : 1 ≤ t := le_max_left _ _
  have hst : s ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hnt : -s ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have htd : t < (d:ℝ) := max_lt (by linarith) (max_lt hsd (by linarith))
  obtain ⟨h₀,L,M,hh,hL,hM,hpt⟩ := point_bound hs hl hu transport
  obtain ⟨D,_,hsp⟩ := spike_bound (s := s) (l := l) hd (zero_lt_one.trans_le ht) htd hu
  refine ⟨M,hM,?_⟩
  intro P hp
  have late : ∀ᶠ n in atTop, (P n).h ≤ h₀ := hp.1.eventually (ge_mem_nhds hh)
  have he (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/2) :
      ∀ᶠ n in atTop, Integrable (gap M (P n)) ∧
        (∫ z, gap M (P n) z) ≤ (∫ z : Flat d, drift s M (P n).h z) +
          ((factor M L t + δ^(-t)) * (∫ z : Flat d, frWeight t z))/(P n).K +
            D * δ^((d:ℝ)-t) := by
    filter_upwards [late] with n hn
    obtain ⟨R,hR,hint,hb⟩ := hsp δ hδ hsmall (P n)
    exact integrated_bound hd hL hM ht hst hnt htd (P n) (hpt _ hn) R hR hint hb
  refine ⟨(he (1/2) (by norm_num) le_rfl).mono fun _ h => h.1, ?_⟩
  change Tendsto (fun n => ∫ z, gap M (P n) z) atTop (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (integral_nonneg (gap_nonneg M (P n)))
  · intro b hb
    obtain ⟨δ,hδ,hsmall,hb'⟩ := small_radius (D := D) (sub_pos.mpr htd) hb
    let A := (factor M L t + δ^(-t)) * (∫ z : Flat d, frWeight t z)
    have hv := drift_tendsto hM (zero_le_one.trans ht) hst htd P hp
    have hA : Tendsto (fun n => A / (P n).K) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hp.2
    have hB := (hv.add hA).add_const (D * δ^((d:ℝ)-t))
    rw [zero_add, zero_add] at hB
    filter_upwards [he δ hδ hsmall, hB.eventually (gt_mem_nhds hb')] with n hn hlt
    exact hn.2.trans_lt hlt

end PotentialRange
end
