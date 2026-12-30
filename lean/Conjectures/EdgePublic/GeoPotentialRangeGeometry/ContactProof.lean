import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ContactMajorant
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.MeanContact

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange.Contact
variable {d : ℕ} {s l u R L : ℝ} {J : ℕ}
variable {P : Scene d s l u} {i j : Fin P.N} {z : Flat d} {X : Data d s l u}

/-- Isolate the self interaction at the displaced point. -/
theorem site_decomp (hL : 1 ≤ L) (P : Scene d s l u) (i : Fin P.N) (z : Flat d) :
    total s P.h P.x (P.chart.act z) - P.a =
      (scaled s P.h P.x i (P.x i) - P.a + kernel s (dst P i z)) +
      (field P L i (P.chart.act z) - field P L i (P.x i)) +
      ∑ j ∈ links P L i, (kernel s (dst P j z) - kernel s (sep P i j)) := by
  have hi : i ∈ closeSites P.x (P.x i) P.h L := by
    simp only [closeSites, mem_filter, mem_univ, true_and, chord_self, zero_div]
    linarith
  have hk : kernel s (chord (P.x i) (P.x i) / P.h) = 0 := by
    rw [chord_self, zero_div]
    rcases lt_trichotomy 0 s with hp | rfl | hn
    · simp [kernel, hp, Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
    · simp [kernel]
    · simp [kernel, hn.ne, hn.not_gt, Real.zero_rpow (neg_ne_zero.mpr hn.ne)]
  rw [scaled_at_site, field_split P.x (P.x i) (P.chart.act z) s P.a P.h L,
    field_split P.x (P.x i) (P.x i) s P.a P.h L,
    ← add_sum_erase _ (fun j => kernel s (chord (P.chart.act z) (P.x j)/P.h)) hi,
    ← add_sum_erase _ (fun j => kernel s (chord (P.x i) (P.x j)/P.h)) hi,
    hk, sum_sub_distrib]
  unfold field sep dst links
  ring

theorem first_bound (h : Ready X P R J) (hi : Site P R i) (hz : z ∈ frBall d R)
    (ha : ∀ k, P.chart.act z ≠ P.x k) (ht : ‖z-P.z i‖ ≤ 1) :
    packet J (z-P.z i) * (scaled s P.h P.x i (P.x i) - P.a + kernel s (dst P i z)) ≤
      P.K * (4^d * profile X.q 4 (P.z i) z) := by
  have hself : sep P i i ≤ 32*X.L := by rw [sep_self]; linarith [X.hL]
  obtain ⟨hD, htz, h4⟩ := site_scaled h hi hz ha hself
  have hac := (P.ha.1 i).trans (penalty_le s
    (div_nonneg (chord_nn _ _) P.hc.1.le) (site_dist hi))
  have hq : 1 ≤ X.q := by linarith [X.hdq,show (2:ℝ) ≤ d by exact_mod_cast X.hd]
  have hk := kernel_close X.hsq hq hD ((site_dst hi z).trans ht)
  have ht4 := div_pos htz (show (0:ℝ) < 4 by norm_num)
  let v := (‖z-P.z i‖/4)^(-X.q)
  have hkv : kernel s (dst P i z) ≤ v := hk.trans
    (Real.rpow_le_rpow_of_nonpos ht4 ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      (by linarith)) (by linarith))
  have hv : 1 ≤ v := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht4
    ((div_le_one (by norm_num : (0:ℝ) < 4)).mpr (by linarith)) (by linarith)
  have hp := penalty_nonneg s (show 0 ≤ R+1 by linarith [h.hR])
  have hb := le_mul_of_one_le_right hp hv
  calc
    _ ≤ packet J (z-P.z i) * ((penalty s (R+1)+1)*v) :=
      mul_le_mul_of_nonneg_left (by linarith only [hac,hkv,hb]) (packet_nn _ _)
    _ ≤ cap d J * ((penalty s (R+1)+1)*v) :=
      mul_le_mul_of_nonneg_right (packet_cap J _) (mul_nonneg (by positivity) (zero_le_one.trans hv))
    _ ≤ P.K * v := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h.self (zero_le_one.trans hv)
    _ = _ := by
      unfold v
      rw [profile_value X.q (by norm_num : (0:ℝ) < 4) (ht.trans (by norm_num)),
        mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (4:ℝ) ≠ 0))]

theorem field_bound (h : Ready X P R J) (hi : Site P R i)
    (ht0 : 0 < ‖z-P.z i‖) (ht : ‖z-P.z i‖ ≤ 1) :
    packet J (z-P.z i) * (field P X.L i (P.chart.act z) - field P X.L i (P.x i)) ≤
      P.K * (4*X.C * profile X.q 1 (P.z i) z) := by
  have hf := X.move P h.small i z ((site_dst hi z).trans ht)
  have hp := packet_profile X.hd X.hdq J zero_lt_one ht0 ht
  rw [div_one] at hp
  have hC := X.hC
  have hK : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1
  have he := mul_le_mul
    (mul_le_mul_of_nonneg_left (site_funds h hi) hC.le)
    (site_dst hi z) (div_nonneg (chord_nn _ _) P.hc.1.le) (by positivity)
  calc
    _ ≤ packet J (z-P.z i) * (X.C * (2*P.K) * ‖z-P.z i‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf.trans he)) (packet_nn _ _)
    _ = X.C * (2*P.K) * (packet J (z-P.z i) * ‖z-P.z i‖) := by ring
    _ ≤ X.C * (2*P.K) * (2*profile X.q 1 (P.z i) z) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem sum_bound (h : Ready X P R J) (hi : Site P R i) (hz : z ∈ frBall d R)
    (ha : ∀ k, P.chart.act z ≠ P.x k) (ht : ‖z-P.z i‖ ≤ 1) :
    packet J (z-P.z i) * (total s P.h P.x (P.chart.act z) - P.a) ≤
      P.K * (4^d * profile X.q 4 (P.z i) z) +
      P.K * (4*X.C * profile X.q 1 (P.z i) z) +
      ∑ j ∈ links P X.L i, (sep P i j)^(-s) *
        bump X.q X.A 4 (sep P i j) (P.z i) (P.z j) z := by
  have hself : sep P i i ≤ 32*X.L := by rw [sep_self]; linarith [X.hL]
  have ht0 := (site_scaled h hi hz ha hself).2.1
  rw [site_decomp X.hL, mul_add, mul_add, mul_sum]
  refine add_le_add (add_le_add (first_bound h hi hz ha ht) (field_bound h hi ht0 ht))
    (sum_le_sum fun j hj => ?_)
  obtain ⟨hD,hw,h4⟩ := site_scaled h hi hz ha (link_close hj)
  exact pair_bound X.hd X.hsq X.hdq X.hA X.hLip (link_sep X hj) hD
    (by norm_num) J ht0 (sep_move hi j z) hw h4

theorem pointwise_bound (h : Ready X P R J) (hi : Site P R i) (hz : z ∈ frBall d R)
    (ha : ∀ k, P.chart.act z ≠ P.x k) (M : ℝ) :
    (if ‖z-P.z i‖ ≤ 1 then P.clip M z * packet J (z-P.z i) else 0) ≤
      majorant X P i z := by
  have hm := majorant_nn X P i z
  split_ifs with ht
  · have hp := packet_nn J (z-P.z i)
    have hK : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1
    have hb := bias_positive P.h z
    have hb4 : bias P.h z ^ (-s) ≤ 4 := by
      refine (Real.rpow_le_rpow_of_exponent_le (bias_one_le _ _)
        (show -s ≤ (2:ℝ) by linarith [X.hs])).trans ?_
      rw [Real.rpow_two]
      nlinarith [site_bias h hz]
    unfold Scene.clip
    rw [max_mul_of_nonneg _ _ hp, zero_mul]
    refine max_le hm ((mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans ?_)
    calc
      _ = bias P.h z ^ (-s) *
          (packet J (z-P.z i) * (total s P.h P.x (P.chart.act z) - P.a)) / P.K := by
        unfold Scene.W Scene.F
        ring
      _ ≤ bias P.h z ^ (-s) / 4 * majorant X P i z := by
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_bound h hi hz ha ht)
            (Real.rpow_nonneg hb.le (-s))) hK.le).trans_eq ?_
        unfold majorant
        ring
      _ ≤ _ := mul_le_of_le_one_left hm ((div_le_one (by norm_num : (0:ℝ) < 4)).mpr hb4)
  · exact hm

end PotentialRange.Contact

namespace PotentialRange
open Contact

theorem local_contact {d : ℕ} {s l u : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hsd : s < (d:ℝ)) (_hl : 0 < l) (hu : 0 < u) (transport : CapTransport d s l u) :
    LocalContact d s l u := by
  obtain ⟨X⟩ := data_exists hd hs hsd hu transport
  obtain ⟨C,hC,H⟩ := majorant_bound X
  intro M _ Q hQ R hR
  refine ⟨C,hC,fun J => ?_⟩
  filter_upwards [ready_eventually X hQ hR J] with n h
  intro i hi hiR
  have site : Site (Q n) R i := ⟨hi,hiR⟩
  obtain ⟨hint,hb⟩ := H h site
  calc
    _ ≤ ∫ z in frBall d R, majorant X (Q n) i z := by
      refine integral_mono_of_nonneg ?_ hint.integrableOn ?_
      · exact Eventually.of_forall fun z => by
          change 0 ≤ if ‖z-(Q n).z i‖ ≤ 1 then
            (Q n).clip M z * packet J (z-(Q n).z i) else 0
          split_ifs
          · exact mul_nonneg (le_max_left _ _) (packet_nn _ _)
          · exact le_rfl
      · filter_upwards [ae_restrict_mem (show MeasurableSet (frBall d R) from
            measurableSet_closedBall), ae_restrict_of_ae ((Q n).ae_avoid hd)] with z hz ha
        exact pointwise_bound h site hz ha M
    _ ≤ ∫ z, majorant X (Q n) i z :=
      setIntegral_le_integral hint (Eventually.of_forall (majorant_nn _ _ _))
    _ ≤ C := hb

theorem mean_contact {d : ℕ} {s l u : ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ))
    (hl : 0 < l) (hu : 0 < u) (transport : CapTransport d s l u) :
    MeanContact d s l u :=
  mean_contact_of_local hd hsd hu (local_contact hd hs hsd hl hu transport)

end PotentialRange
end
