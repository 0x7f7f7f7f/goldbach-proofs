import Mathlib
import Conjectures.Erdos.P89.Geometry

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Iteration -/
section
noncomputable section
open Filter Finset
open scoped Topology Classical

namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dense_card {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a * n ≤ (m : ℝ) → 2 ≤ m ∧ W n ≤ 2 * W m := by
  filter_upwards [eventually_ge_atTop 1, tendsto_L.eventually (eventually_ge_atTop (-2 * Real.log a)),
    tendsto_W.eventually (eventually_ge_atTop (2 * Real.log 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / a))]
    with n hn hl hw hlarge
  intro m hm
  have hm' : 2 ≤ m := by
    have h : (2 : ℝ) ≤ m := ((div_le_iff₀' ha).mp hlarge).trans hm
    exact_mod_cast h
  refine ⟨hm', ?_⟩
  have hlog : Real.log a + L n ≤ L m := by
    unfold L
    rw [← Real.log_mul ha.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  have hl' : L n ≤ 2 * L m := by linarith
  have hu := Real.log_le_log (L_pos hn) hl'
  rw [Real.log_mul (by norm_num) (L_pos (by omega : 1 ≤ m)).ne'] at hu
  change W n ≤ Real.log 2 + W m at hu
  change 2 * Real.log 2 ≤ W n at hw
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_degree {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 100 * W n ^ 2 ≤ (δ * W n) ^ 3 := by
  filter_upwards [tendsto_W.eventually (eventually_ge_atTop (100 / δ ^ 3))] with n hn
  have h : 100 ≤ W n * δ ^ 3 := (div_le_iff₀ (by positivity)).mp hn
  calc
    _ ≤ (W n * δ ^ 3) * W n ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_cutoff {δ₀ C : ℝ} (_hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (y : ℝ) :
    ∃ B : ℝ, 0 < B ∧ y ≤ B ∧
      (∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2) ∧
      (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
        ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
          InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3)) := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 himp
  let B := max (max x y) (max 1 (2*C))
  have hB : 1 ≤ B := le_trans (le_max_left ..) (le_max_right ..)
  refine ⟨B,by linarith, (le_max_right x y).trans (le_max_left ..), ?_, fun t ht => hx t (le_trans (le_trans
    (le_max_left x y) (le_max_left ..)) ht)⟩
  intro t ht
  have ht₁ := hB.trans ht
  have ht₂ : 2*C ≤ t := le_trans (le_trans (le_max_right ..) (le_max_right ..)) ht
  have hp : t ≤ t ^ 4 := le_self_pow₀ ht₁ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem common_cutoff {δ₀ C : ℝ} (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀) :
    ∃ B : ℝ, 0 < B ∧
      (∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2) ∧
      (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
        ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
          InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3)) ∧
      (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t →
        Real.exp (-(Real.exp t) ^ 110) ≤ ratio P) := by
  obtain ⟨y,hy⟩ := eventually_atTop.1 hterm
  obtain ⟨B,hB,hBy,loss,step⟩ := step_cutoff hC himp y
  exact ⟨B,hB,loss,step,fun t ht => hy t (hBy.trans ht)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem transport_size {s m q C t : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hc : C / t ^ 4 ≤ 1/2)
    (h : s * (1 - C / t ^ 4) ≤ m)
    (step : m * (1 - C / t ^ 4) ≤ q) :
    s * (1 - C / (t / 2) ^ 4) ≤ q := by
  have hc' : 0 ≤ C / t ^ 4 := by positivity
  have he : C / (t / 2) ^ 4 = 16 * (C / t ^ 4) := by ring
  rw [he]
  calc
    _ ≤ s * ((1 - C / t ^ 4) * (1 - C / t ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ hs
      nlinarith only [hc',sq_nonneg (C / t ^ 4)]
    _ = s * (1 - C / t ^ 4) * (1 - C / t ^ 4) := by ring
    _ ≤ m * (1 - C / t ^ 4) := mul_le_mul_of_nonneg_right h (by linarith)
    _ ≤ q := step

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem descend {P : Finset ℂ} {δ₀ C B t₀ s : ℝ}
    (hB : 0 < B) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (loss : ∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2)
    (step : ∀ t : ℝ, B ≤ t → ∀ Q : Finset ℂ, Admissible Q δ₀ t → ratio Q ≤ 1/2 →
      ∃ R ⊆ Q, (Q.card : ℝ) * (1 - C / t ^ 4) ≤ R.card ∧
        InBox R (Real.exp (t / 2)) ((t / 2) ^ 3))
    (valid : ∀ Q ⊆ P, s / 2 ≤ (Q.card : ℝ) →
      2 ≤ Q.card ∧ t₀ ≤ δ₀ * W Q.card ∧ ratio Q ≤ 1/2)
    {t : ℝ} (ht : B ≤ t) (hu : t ≤ t₀)
    {Q : Finset ℂ} (hq : Q ⊆ P) (hn : s * (1 - C / t ^ 4) ≤ Q.card)
    (hbox : InBox Q (Real.exp t) (t ^ 3)) :
    ∃ R ⊆ P, s / 2 ≤ (R.card : ℝ) ∧
      ∃ u : ℝ, B ≤ u ∧ u ≤ 2 * B ∧ Admissible R δ₀ u := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t/B) (show (1 : ℝ) < 2 by norm_num)
  have bound : t ≤ 2 ^ k * B := ((div_lt_iff₀ hB).mp hk).le
  clear hk
  induction k generalizing t Q with
  | zero =>
    have hhalf : s / 2 ≤ (Q.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (loss t ht) hs
      linarith
    obtain ⟨h2,hw,_⟩ := valid Q hq hhalf
    rw [pow_zero,one_mul] at bound
    exact ⟨Q,hq,hhalf,t,ht,by linarith,h2,hu.trans hw,hbox⟩
  | succ k ih =>
    have hhalf : s / 2 ≤ (Q.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (loss t ht) hs
      linarith
    obtain ⟨h2,hw,hr⟩ := valid Q hq hhalf
    have hadm : Admissible Q δ₀ t := ⟨h2,hu.trans hw,hbox⟩
    by_cases stop : t ≤ 2 * B
    · exact ⟨Q,hq,hhalf,t,ht,stop,hadm⟩
    obtain ⟨R,hrq,hrn,hrb⟩ := step t ht Q hadm hr
    rw [pow_succ] at bound
    exact ih (t := t/2) (by linarith) (by linarith) (hrq.trans hq)
      (transport_size hs hC (loss t ht) hn hrn) hrb (by linarith)

end Erdos89
end
end


/- Reduction -/
section
noncomputable section
open Filter Finset
open scoped Topology Classical

namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_box_on_bad_sequence (hA : Degree) (hB : FirstBox)
    {P : ℕ → Finset ℂ} (bad : BadSequence P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ δ₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ i in atTop, ∃ Q ⊆ P i, c * (P i).card ≤ (Q.card : ℝ) ∧
        InBox Q (Real.exp (δ * W (P i).card)) ((δ * W (P i).card) ^ 3) := by
  have hf : ∀ᶠ i in atTop, FieldModel (P i) (100 * W (P i).card ^ 2) := by
    filter_upwards [bad.1.eventually hA, bad.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with i ha hr
    exact ha (P i) rfl (le_of_lt hr)
  obtain ⟨δ₁,hδ₁,h⟩ := hB P bad hf
  let δ := min δ₁ (δ₀ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₀)
  obtain ⟨c,hc,hfreq⟩ := h δ hδ (min_le_left ..)
  refine ⟨δ,hδ,by linarith [show δ ≤ δ₀ / 2 from min_le_right ..],c,hc,?_⟩
  refine (hfreq.and_eventually (bad.1.eventually (initial_degree hδ))).mono ?_
  rintro i ⟨⟨Q,hQ,hn,hb⟩,hd⟩
  exact ⟨Q,hQ,hn,hb.mono le_rfl hd⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_bad_sequence (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀)
    (P : ℕ → Finset ℂ) (bad : BadSequence P) : False := by
  obtain ⟨B,hBpos,loss,step,term⟩ := common_cutoff hC himp hterm
  obtain ⟨δ,hδ,hδ',c,hc,hfreq⟩ := first_box_on_bad_sequence hA hB bad hδ₀
  let b := Real.exp (-(Real.exp (2*B)) ^ 110)
  have hb : 0 < b := Real.exp_pos _
  let a := c/2
  have ha : 0 < a := half_pos hc
  have hlarge := (tendsto_W.comp bad.1).eventually (eventually_ge_atTop (B / δ))
  have hcard := bad.1.eventually (dense_card ha)
  have hsmall := bad.2.eventually (gt_mem_nhds (show 0 < a * min (1/2) b from
    mul_pos ha (lt_min (by norm_num) hb)))
  obtain ⟨i,⟨Q,hQ,hn,hbox⟩,hl,hv,hr⟩ :=
    (hfreq.and_eventually (hlarge.and (hcard.and hsmall))).exists
  let n := (P i).card
  let t₀ := δ * W n
  change B / δ ≤ W n at hl
  change ratio (P i) < a * min (1/2) b at hr
  change c * (n : ℝ) ≤ (Q.card : ℝ) at hn
  have ht : B ≤ t₀ := (div_le_iff₀' hδ).mp hl
  have small (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
      2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R < min (1/2) b := by
    have hsize : a * n ≤ (R.card : ℝ) := by unfold a; linarith
    obtain ⟨h2,hw⟩ := hv R.card hsize
    have hwn : 0 ≤ W n := by linarith [div_pos hBpos hδ]
    change W n ≤ 2 * W R.card at hw
    refine ⟨h2, ?_, ratio_subset_lt hR (by omega) hsize (le_min (by norm_num) hb.le) hr⟩
    calc
      t₀ ≤ (δ₀ / 2) * W n := mul_le_mul_of_nonneg_right (by linarith) hwn
      _ ≤ (δ₀ / 2) * (2 * W R.card) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have valid (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
      2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R ≤ 1/2 := by
    obtain ⟨h2,hw,hmin⟩ := small R hR hrn
    exact ⟨h2,hw,hmin.le.trans (min_le_left ..)⟩
  have hstart : (Q.card : ℝ) * (1 - C / t₀ ^ 4) ≤ Q.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  obtain ⟨R,hR,hrn,u,hu,h2b,hadm⟩ :=
    descend hBpos (Nat.cast_nonneg Q.card) hC loss step valid ht le_rfl hQ hstart hbox
  have hlow : b ≤ ratio R := by
    refine le_trans ?_ (term u hu R hadm)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h2b) _)
  exact (not_lt_of_ge hlow) (lt_of_lt_of_le (small R hR hrn).2.2 (min_le_right ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem planar_of_assertions (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀) : PlanarBound := by
  rw [planar_iff_complex]
  by_contra h
  obtain ⟨P,bad⟩ := counterexamples h
  exact no_bad_sequence hA hB hδ₀ hC himp hterm P bad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem erdos89_of_assertions (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀) : ErdosBound :=
  planar_iff_bigO.mp (planar_of_assertions hA hB hδ₀ hC himp hterm)

end Erdos89
end
end


/- CompactReduction -/
section
noncomputable section
open Filter Finset
open scoped Topology Classical

namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def FixedBoxBound : Prop :=
  ∀ T d : ℝ, 0 < T → 0 < d →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      InBox P T d → c ≤ ratio P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bounded_boxes_of_bad (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (himp : Improvement δ₀ C)
    {P : ℕ → Finset ℂ} (bad : BadSequence P) :
    ∃ T d a : ℝ, 0 < T ∧ 0 < d ∧ 0 < a ∧
      ∃ᶠ i in atTop, ∃ Q ⊆ P i, a * (P i).card ≤ (Q.card : ℝ) ∧ InBox Q T d := by
  obtain ⟨B,hBpos,_,loss,step⟩ := step_cutoff hC himp 0
  obtain ⟨δ,hδ,hδ',c,hc,hfreq⟩ := first_box_on_bad_sequence hA hB bad hδ₀
  let a := c/2
  have ha : 0 < a := half_pos hc
  have hlarge := (tendsto_W.comp bad.1).eventually (eventually_ge_atTop (B / δ))
  have hcard := bad.1.eventually (dense_card ha)
  have hsmall := bad.2.eventually (gt_mem_nhds (show (0 : ℝ) < a * (1/2) by positivity))
  refine ⟨Real.exp (2*B),(2*B)^3,a,Real.exp_pos _,by positivity,ha,?_⟩
  refine (hfreq.and_eventually (hlarge.and (hcard.and hsmall))).mono ?_
  rintro i ⟨⟨Q,hQ,hn,hbox⟩,hl,hv,hr⟩
  let n := (P i).card
  let t₀ := δ * W n
  change B / δ ≤ W n at hl
  change ratio (P i) < a * (1/2) at hr
  change c * (n : ℝ) ≤ (Q.card : ℝ) at hn
  have ht : B ≤ t₀ := (div_le_iff₀' hδ).mp hl
  have valid (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
      2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R ≤ 1/2 := by
    have hsize : a * n ≤ (R.card : ℝ) := by unfold a; linarith
    obtain ⟨h2,hw⟩ := hv R.card hsize
    have hwn : 0 ≤ W n := by linarith [div_pos hBpos hδ]
    change W n ≤ 2 * W R.card at hw
    refine ⟨h2, ?_, (ratio_subset_lt hR (by omega) hsize (by norm_num) hr).le⟩
    calc
      t₀ ≤ (δ₀ / 2) * W n := mul_le_mul_of_nonneg_right (by linarith) hwn
      _ ≤ (δ₀ / 2) * (2 * W R.card) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have hstart : (Q.card : ℝ) * (1 - C / t₀ ^ 4) ≤ Q.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  obtain ⟨R,hR,hrn,u,hu,h2b,hadm⟩ :=
    descend hBpos (Nat.cast_nonneg Q.card) hC loss step valid ht le_rfl hQ hstart hbox
  refine ⟨R,hR,?_,hadm.2.2.mono (Real.exp_le_exp.mpr h2b)
    (pow_le_pow_left₀ (hBpos.le.trans hu) h2b _)⟩
  change a * n ≤ (R.card : ℝ)
  unfold a
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem planar_of_fixed_box (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (himp : Improvement δ₀ C)
    (fixed : FixedBoxBound) : PlanarBound := by
  rw [planar_iff_complex]
  by_contra h
  obtain ⟨P,bad⟩ := counterexamples h
  obtain ⟨T,d,a,hT,hd,ha,freq⟩ := bounded_boxes_of_bad hA hB hδ₀ hC himp bad
  obtain ⟨b,hb,hbound⟩ := fixed T d hT hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  have small := bad.2.eventually (gt_mem_nhds (mul_pos ha hb))
  have large := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp bad.1).eventually
    (eventually_ge_atTop (((N : ℝ) + 1) / a))
  obtain ⟨i,⟨Q,hQ,hn,hbox⟩,hs,hl⟩ := (freq.and_eventually (small.and large)).exists
  have hc : N + 1 ≤ Q.card := by
    have hreal : (N : ℝ) + 1 ≤ Q.card := ((div_le_iff₀' ha).mp hl).trans hn
    exact_mod_cast hreal
  exact not_lt_of_ge (hN Q.card (by omega) Q rfl hbox)
    (ratio_subset_lt hQ (by omega) hn hb.le hs)

end Erdos89
end
end


/- Hermite -/
section
noncomputable section
open Filter Finset NumberField
open scoped Classical

namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def StableField.toIntermediate (F : StableField) : IntermediateField ℚ ℂ :=
  F.K.toIntermediateField (fun q => by
    change (q : ℂ) ∈ F.K
    rw [← map_ratCast F.K.subtype]
    exact (q : F.K).property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def StableField.embedded (F : StableField) :
    {E : IntermediateField ℚ ℂ // FiniteDimensional ℚ E} :=
  ⟨F.toIntermediate, show FiniteDimensional ℚ F.K from inferInstance⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem StableField.embedded_injective : Function.Injective StableField.embedded := by
  rintro ⟨K,h⟩ ⟨K',h'⟩ e
  have : K = K' := congrArg (fun E => E.val.toSubfield) e
  subst K'
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_box_fields (T : ℝ) :
    {F : StableField | Real.log |(discr F.K : ℝ)| ≤ T}.Finite := by
  refine Set.Finite.of_finite_image (f := StableField.embedded) ?_
    StableField.embedded_injective.injOn
  apply (finite_of_discr_bdd ℂ ⌈Real.exp T⌉₊).subset
  rintro _ ⟨F,hF,rfl⟩
  have hD : 0 < |(discr F.K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_ne_zero F.K)
  have h : |(discr F.K : ℝ)| ≤ (⌈Real.exp T⌉₊ : ℝ) :=
    ((Real.log_le_iff_le_exp hD).mp hF).trans (Nat.le_ceil _)
  change |discr F.K| ≤ (⌈Real.exp T⌉₊ : ℤ)
  exact_mod_cast h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def FieldBoxBound (F : StableField) (T : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
    Nonempty (BoxData P F T) → c ≤ ratio P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem uniform_finite_fields {T : ℝ} (h : ∀ F : StableField, FieldBoxBound F T)
    {S : Set StableField} (hs : S.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ∀ F ∈ S, Nonempty (BoxData P F T) → c ≤ ratio P := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ hm => (Set.notMem_empty _ hm).elim⟩
  | @insert F S _ _ ih =>
    obtain ⟨c,hc,hS⟩ := ih
    obtain ⟨b,hb,hF⟩ := h F
    refine ⟨min b c,lt_min hb hc,?_⟩
    filter_upwards [hS,hF] with n hn hfn
    intro P hp E hE hbox
    rcases Set.mem_insert_iff.mp hE with rfl|hE
    · exact (min_le_left ..).trans (hfn P hp hbox)
    · exact (min_le_right ..).trans (hn P hp E hE hbox)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_box_of_fields (h : ∀ (F : StableField) (T : ℝ), 0 < T → FieldBoxBound F T) :
    FixedBoxBound := by
  intro T d hT _
  obtain ⟨c,hc,h'⟩ := uniform_finite_fields (fun F => h F T hT) (finite_box_fields T)
  refine ⟨c,hc,?_⟩
  filter_upwards [h'] with n hn
  rintro P hp ⟨F,_,⟨b⟩⟩
  exact hn P hp F b.discr ⟨b⟩

end Erdos89
end
end


/- Balancing -/
section
noncomputable section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal

namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem StableField.degree_pos (F : StableField) : 0 < F.degree := Module.finrank_pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_pow {d : ℕ} (hd : 0 < d) (n : ℕ) : scale d n ^ d = (n : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos (by positivity) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_one_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale d n := by
  exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def geomFactor (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBound K 1).toReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem geomFactor_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ geomFactor K :=
  ENNReal.toReal_nonneg

section
variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bound_toReal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (minkowskiBound K I).toReal =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * geomFactor K := by
  have h : 0 ≤ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg _
  unfold geomFactor minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, map_one,
    Rat.cast_one, ENNReal.ofReal_one,one_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h, ENNReal.toReal_mul, mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem radius_product (R : (K →+* ℂ) → ℝ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) :
    ∏ w : InfinitePlace K, R w.embedding ^ w.mult = ∏ σ, R σ := by
  have he (σ : K →+* ℂ) : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with h|h
    · rw [h]
    · exact paired _ _ fun z => congrArg (fun f => f z) h.symm
  have hm : ∀ σ ∈ (univ : Finset (K →+* ℂ)), InfinitePlace.mk σ ∈ univ :=
    fun _ _ => mem_univ _
  simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
    prod_fiberwise_of_maps_to' hm (fun w => R w.embedding)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem body_lower (f : InfinitePlace K → ℝ≥0) :
    (∏ w, (f w : ℝ) ^ w.mult) ≤
      (MeasureTheory.volume (convexBodyLT K f)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp only [NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (NNReal.coe_le_coe.mpr
    (one_le_convexBodyLTFactor K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exists_small_multiplier (I : FractionalIdeal (𝓞 K)⁰ K) (hi : I ≠ 0)
    (R : (K →+* ℂ) → ℝ) (pos : ∀ σ, 0 < R σ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ)
    {B : ℝ} (hb : 0 < B)
    (vol : geomFactor K * (∏ σ, R σ) <
      B ^ Module.finrank ℚ K * (FractionalIdeal.absNorm I : ℝ)) :
    ∃ a ∈ I⁻¹, a ≠ 0 ∧ ∀ σ : K →+* ℂ, ‖σ a‖ * R σ < B := by
  let J := Units.mk0 I⁻¹ (inv_ne_zero hi)
  let f : InfinitePlace K → ℝ≥0 :=
    fun w => ⟨B / R w.embedding, (div_pos hb (pos _)).le⟩
  have eq : (∏ w, (f w : ℝ) ^ w.mult) =
      B ^ Module.finrank ℚ K / (∏ σ, R σ) := by
    change (∏ w : InfinitePlace K, (B / R w.embedding) ^ w.mult) = _
    simp_rw [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, radius_product R paired]
  have hn : 0 < (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp hi))
  have lt : (minkowskiBound K J).toReal < (∏ w, (f w : ℝ) ^ w.mult) := by
    rw [eq, bound_toReal, show (↑J : FractionalIdeal (𝓞 K)⁰ K) = I⁻¹ from rfl, map_inv₀,
      Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_div_iff₀ hn (prod_pos fun σ _ => pos σ)).mpr vol
  have htop : MeasureTheory.volume (convexBodyLT K f) ≠ ⊤ := by
    rw [convexBodyLT_volume]
    finiteness
  have hm := (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K J).ne htop).mp
    (lt.trans_le (body_lower f))
  obtain ⟨a,ha,h0,h⟩ := exists_ne_zero_mem_ideal_lt K J hm
  refine ⟨a,ha,h0,fun σ => ?_⟩
  have hR : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with e|e
    · rw [e]
    · exact paired _ _ fun z => congrArg (fun g => g z) e.symm
  have ha' := h (InfinitePlace.mk σ)
  change ‖σ a‖ < B / R (InfinitePlace.mk σ).embedding at ha'
  rw [hR] at ha'
  exact (lt_div_iff₀ (pos _)).mp ha'

end
end Erdos89
end
end


/- Integral -/
section
noncomputable section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors

namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def StableField.evalC (F : StableField) : 𝓞 F.K →+* ℂ :=
  F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem StableField.evalC_injective (F : StableField) : Function.Injective F.evalC :=
  F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def direct (u v : ℂ) (x : ℂ) := u*x + v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem direct_injective {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Function.Injective (direct u v) :=
  fun _ _ e => mul_left_cancel₀ hu (add_right_cancel e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dist_direct (u v x y : ℂ) :
    dist (direct u v x) (direct u v y) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,direct,direct,add_sub_add_right_eq_sub,← mul_sub,norm_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem distanceSet_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    distanceSet (P.image (direct u v)) = (distanceSet P).image (‖u‖ * ·) := by
  ext d
  constructor
  · intro h
    obtain ⟨z,hz,w,hw,hne,rfl⟩ := mem_distanceSet.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨dist x y,
      mem_distanceSet.mpr ⟨x,hx,y,hy,fun e => hne (congrArg _ e),rfl⟩,
      (dist_direct u v x y).symm⟩
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hr
    exact mem_distanceSet.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
      (direct_injective hu v).ne hne,dist_direct u v x y⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem distinctDistances_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    distinctDistances (P.image (direct u v)) = distinctDistances P := by
  unfold distinctDistances
  rw [distanceSet_direct hu]
  exact card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ratio_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    ratio (P.image (direct u v)) = ratio P := by
  unfold ratio
  rw [distinctDistances_direct hu,card_image_of_injective _ (direct_injective hu v)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Balanced {K : Type} [Field K] [NumberField K] (A : Finset (𝓞 K)) (C : ℝ) : Prop :=
  ∀ x ∈ A, ∀ σ : K →+* ℂ, ‖σ x‖ ≤ C * scale (Module.finrank ℚ K) A.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def IntegralBound (F : StableField) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (𝓞 F.K), A.card = n → Balanced A C → c ≤ ratio (A.image F.evalC)

section
variable {F : StableField} {P : Finset ℂ} {T : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def balancingCost (F : StableField) (T : ℝ) := geomFactor F.K * Real.exp T + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem balancingCost_one_le (F : StableField) (T : ℝ) : 1 ≤ balancingCost F T :=
  le_add_of_nonneg_left (mul_nonneg (geomFactor_nonneg _) (Real.exp_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BoxData.multiplier (b : BoxData P F T) (hp : 0 < P.card) :
    ∃ a ∈ b.lattice⁻¹, a ≠ 0 ∧ ∀ σ : F.K →+* ℂ,
      ‖σ a‖ * b.R σ < balancingCost F T * scale F.degree P.card := by
  have hC := balancingCost_one_le F T
  have hn : 0 < (FractionalIdeal.absNorm b.lattice : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg b.lattice)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp b.nonzero))
  have hscale := scale_pos F.degree hp
  have hC' : 0 < balancingCost F T := zero_lt_one.trans_le hC
  refine exists_small_multiplier b.lattice b.nonzero b.R b.pos b.paired
    (mul_pos hC' hscale) ?_
  change _ < _ ^ F.degree * _
  rw [mul_pow,scale_pow F.degree_pos]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.volume (geomFactor_nonneg F.K))
  calc
    _ = geomFactor F.K * Real.exp T * P.card * (FractionalIdeal.absNorm b.lattice : ℝ) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ hn
      apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr hp)
      exact lt_of_lt_of_le (lt_add_one _) (le_self_pow₀ hC F.degree_pos.ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def commonDenom (T : ℝ) : ℕ := (⌈Real.exp T⌉₊).factorial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem commonDenom_pos (T : ℝ) : 0 < commonDenom T := Nat.factorial_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BoxData.integral (b : BoxData P F T) {a : F.K} (ha : a ∈ b.lattice⁻¹)
    (x : ℂ) (hx : x ∈ P) :
    ∃ y : 𝓞 F.K, (y : F.K) =
      (commonDenom T : F.K) * (a * (⟨b.u*x+b.v,b.image x hx⟩ : F.K)) := by
  obtain ⟨m,hm,hmt,hmem⟩ := b.clears x hx
  have h := FractionalIdeal.mul_mem_mul ha hmem
  rw [inv_mul_cancel₀ b.nonzero] at h
  obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F.K)⁰).mp h
  have hm' : m ≤ ⌈Real.exp T⌉₊ := by exact_mod_cast hmt.trans (Nat.le_ceil _)
  obtain ⟨k,hk⟩ : m ∣ commonDenom T := Nat.dvd_factorial hm hm'
  refine ⟨k * z,?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,hz,hk,Nat.cast_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def integralCost (F : StableField) (T : ℝ) :=
  (commonDenom T : ℝ) * balancingCost F T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem integralCost_one_le (F : StableField) (T : ℝ) : 1 ≤ integralCost F T :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (commonDenom_pos T : 1 ≤ commonDenom T))
    (balancingCost_one_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BoxData.balance (b : BoxData P F T) (hp : 0 < P.card) :
    ∃ A : Finset (𝓞 F.K), A.card = P.card ∧ Balanced A (integralCost F T) ∧
      ratio (A.image F.evalC) = ratio P := by
  obtain ⟨a,ha,h0,hsmall⟩ := b.multiplier hp
  choose f hf using (fun z : P => b.integral ha z.val z.property)
  let A := P.attach.image f
  let w : ℂ := commonDenom T * (a : ℂ)
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (commonDenom_pos T).ne')
    (F.K.subtype.injective.ne <| h0)
  have hu := mul_ne_zero hw b.hu
  have he (z : P) : F.evalC (f z) = direct (w*b.u) (w*b.v) z := by
    change ((f z : F.K) : ℂ) = _
    rw [hf z]
    have hc : ((commonDenom T : F.K) : ℂ) = (commonDenom T : ℂ) :=
      map_natCast F.K.subtype _
    simp only [Subfield.coe_mul, hc, direct,w]
    ring
  have hinj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply direct_injective hu (w*b.v)
    rw [← he,← he,e]
  have hc : A.card = P.card := by
    unfold A
    rw [card_image_of_injective _ hinj,card_attach]
  refine ⟨A,hc,?_,?_⟩
  · intro y hy σ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [hf x, map_mul, map_mul, map_natCast, norm_mul, norm_mul, Complex.norm_natCast,hc]
    unfold integralCost
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (b.bounded x.val x.property σ)
      (norm_nonneg _)).trans (hsmall σ).le
  · have heq : A.image F.evalC = P.image (direct (w*b.u) (w*b.v)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        obtain ⟨x,_,rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨_,x.property,(he x).symm⟩
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨_,mem_image_of_mem f (mem_attach P ⟨x,hx⟩),he _⟩
    rw [heq,ratio_direct hu]

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem IntegralBound.to_field_box {F : StableField} (h : IntegralBound F) (T : ℝ) :
    FieldBoxBound F T := by
  obtain ⟨c,hc,h'⟩ := h (integralCost F T) (integralCost_one_le F T)
  refine ⟨c,hc,?_⟩
  filter_upwards [h',eventually_gt_atTop 0] with n hn hpos
  rintro P hp ⟨b⟩
  obtain ⟨A,ha,hb,heq⟩ := b.balance (hp.symm ▸ hpos)
  rw [← heq]
  exact hn A (ha.trans hp) hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_box_of_integral (h : ∀ F : StableField, IntegralBound F) :
    FixedBoxBound :=
  fixed_box_of_fields fun F T _ => (h F).to_field_box T

end Erdos89
end
end


/- Packing -/
section
noncomputable section
open Finset NumberField
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_box (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {x : 𝓞 K | ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
  exact fun x hx => ⟨RingOfIntegers.isIntegral_coe x,hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def box (K : Type) [Field K] [NumberField K] (R : ℝ) : Finset (𝓞 K) :=
  (finite_box K R).toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_box {R : ℝ} {x : 𝓞 K} :
    x ∈ box K R ↔ ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R :=
  Set.Finite.mem_toFinset _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_mono {R S : ℝ} (h : R ≤ S) : box K R ⊆ box K S :=
  fun _ hx => mem_box.mpr fun σ => (mem_box.mp hx σ).trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem add_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x+y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sub_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x-y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_of_balanced {A : Finset (𝓞 K)} {C : ℝ} (h : Balanced A C) :
    A ⊆ box K (C * scale (Module.finrank ℚ K) A.card) :=
  fun x hx => mem_box.mpr (h x hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reduction_injective {A : Finset (𝓞 K)} {R : ℝ} (h : A ⊆ box K R)
    {m : ℕ} (hm : 2*R < (m : ℝ)) :
    Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)})) (A : Set (𝓞 K)) := by
  intro x hx y hy e
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  by_cases h0 : v = 0
  · exact sub_eq_zero.mp (by simpa [h0] using hv)
  obtain ⟨σ,hσ⟩ : ∃ σ : K →+* ℂ, 1 ≤ ‖emb σ v‖ := exists_conjugate_one_le_norm h0
  have hxy := mem_box.mp (sub_box (h hx) (h hy)) σ
  rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
  have := le_mul_of_one_le_right (Nat.cast_nonneg m : (0:ℝ) ≤ m) hσ
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_box_nat {R : ℝ} (K : Type) [Field K] [NumberField K]
    {m : ℕ} (hm : 2*R < (m : ℝ)) (hpos : m ≠ 0) :
    (box K R).card ≤ m ^ Module.finrank ℚ K := by
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hc : Nat.card (𝓞 K ⧸ I) = m ^ Module.finrank ℚ K := by
    rw [← Ideal.absNorm_eq_natCard]
    unfold I
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
  have hi := reduction_injective (K := K) (A := box K R) (Subset.refl _) hm
  have hcard := Nat.card_le_card_of_injective
    (fun x : ↥(box K R) => Ideal.Quotient.mk I x) (fun x y he =>
      Subtype.ext (hi x.property y.property he))
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  exact hcard

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_box (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R) :
    ((box K R).card : ℝ) ≤ (2*R+1)^Module.finrank ℚ K := by
  have hm : 2*R < (↑(⌊2*R⌋₊ + 1) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  apply le_trans (Nat.cast_le.mpr (card_box_nat K hm (Nat.succ_ne_zero _)))
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ 2*R by positivity)]) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_scaled_box (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C)
    {n : ℕ} (hn : 0 < n) :
    ((box K (C * scale (Module.finrank ℚ K) n)).card : ℝ) ≤
      (2*C+1)^Module.finrank ℚ K * n := by
  have h := scale_one_le (Module.finrank ℚ K) hn
  have hp := scale_pos (Module.finrank ℚ K) hn
  apply (card_box K (mul_nonneg hc hp.le)).trans
  calc
    _ ≤ ((2*C+1) * scale (Module.finrank ℚ K) n)^Module.finrank ℚ K :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [mul_pow,scale_pow Module.finrank_pos]

end Erdos89.Lattice
end
end


/- Slabs -/
section
noncomputable section
open Finset NumberField Filter
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def slab (P : Finset (𝓞 K)) (σ : K →+* ℂ) (c r : ℝ) :=
  P.filter (fun x => |(emb σ x).re - c| < 2*r)

omit [NumberField K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slab_shift {P : Finset (𝓞 K)} (σ : K →+* ℂ) {c r : ℝ} {m : ℕ}
    (hm : 4*r < m) {x y : 𝓞 K} (hx : x ∈ slab P σ c r) (hy : y ∈ slab P σ c r)
    {i j : ℕ} (h : x + (↑(i*m) : 𝓞 K) = y + ↑(j*m)) : j ≤ i := by
  by_contra! hji
  have hj : ((i*m+m:ℕ):ℝ) ≤ ↑(j*m) := by
    exact_mod_cast (show i*m+m ≤ j*m by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hji)
  have he := congrArg (fun z => (emb σ z).re) h
  simp only [map_add,map_natCast,Complex.add_re,Complex.natCast_re] at he
  rw [Nat.cast_add] at hj
  linarith [(abs_lt.mp (mem_filter.mp hx).2).2,(abs_lt.mp (mem_filter.mp hy).2).1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slab_card {P : Finset (𝓞 K)} {C R r : ℝ} (hP : P ⊆ box K (C*R))
    {J : ℕ} (hr : 0 ≤ r) (hJ : (J:ℝ) * (4*r+1) ≤ R) (σ : K →+* ℂ) (c : ℝ) :
    J * (slab P σ c r).card ≤ (box K ((C+1)*R)).card := by
  let m := ⌊4*r⌋₊ + 1
  have hm : 4*r < m := by unfold m; push_cast; exact Nat.lt_floor_add_one _
  have hm' : (m:ℝ) ≤ 4*r+1 := by
    unfold m
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  let f (a : ℕ × 𝓞 K) := a.2 + (↑(a.1*m) : 𝓞 K)
  rw [← card_range J,← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,x⟩ ha
    obtain ⟨hi,hx⟩ := mem_product.mp ha
    have hii : (i:ℝ) ≤ J := Nat.cast_le.mpr (mem_range.mp hi).le
    have hbox : (↑(i*m) : 𝓞 K) ∈ box K R := by
      apply mem_box.mpr
      intro τ
      rw [map_natCast,Complex.norm_natCast,Nat.cast_mul]
      exact (mul_le_mul hii hm' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hJ
    rw [add_mul,one_mul]
    exact add_box (hP (mem_filter.mp hx).1) hbox
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    have hi := (mem_product.mp hx).2
    have hj := (mem_product.mp hy).2
    obtain rfl : i = j := le_antisymm (slab_shift σ hm hj hi he.symm) (slab_shift σ hm hi hj he)
    exact Prod.ext rfl (add_right_cancel he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_top {d : ℕ} (h : 0 < d) : Tendsto (scale d) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < (d:ℝ)⁻¹ by positivity)).comp tendsto_natCast_atTop_atTop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem outside_slabs (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset (𝓞 K), P.card = n →
    P ⊆ box K (C * scale (Module.finrank ℚ K) n) → ∀ c : (K →+* ℂ) → ℝ,
    ∃ T ⊆ P, (n:ℝ)/2 ≤ T.card ∧ ∀ y ∈ T, ∀ σ : K →+* ℂ,
      2 * (ρ * scale (Module.finrank ℚ K) n) ≤ |(emb σ y).re - c σ| := by
  let d := Module.finrank ℚ K
  let b := (2*(C+1)+1)^d
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*d*b)
  have hj : 0 < (J:ℝ) := lt_of_le_of_lt (by positivity) hJ
  let ρ := 1 / (8*(J:ℝ))
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), (scale_top (d:=d) Module.finrank_pos).eventually_ge_atTop
    (2*(J:ℝ))] with n hn hr P hP hp c
  let R := scale d n
  let S (σ) := slab P σ (c σ) (ρ*R)
  let U := univ.biUnion S
  have hrad : (J:ℝ)*(4*(ρ*R)+1) ≤ R := by
    have he : (J:ℝ)*(4*(ρ*R)+1) = R/2+J := by unfold ρ; field_simp; ring
    rw [he]
    change 2*(J:ℝ) ≤ R at hr
    linarith
  have hs (σ) : (J:ℝ)*(S σ).card ≤ b*n := by
    have hr' := scale_pos d hn
    exact (Nat.cast_le (α:=ℝ) |>.mpr (slab_card hp
      (show 0 ≤ ρ*R by unfold ρ R; positivity) hrad σ (c σ)) |>.trans'
      (by simp only [S,Nat.cast_mul, le_refl])).trans (card_scaled_box K (by positivity) hn)
  have hu : (J:ℝ)*U.card ≤ (d:ℝ)*(b*n) := by
    have hct : (U.card:ℝ) ≤ ∑ σ, ((S σ).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=univ) (t:=S))
    apply (mul_le_mul_of_nonneg_left hct hj.le).trans
    rw [mul_sum]
    apply (sum_le_sum (fun σ _ => hs σ)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  have hu' : (U.card:ℝ) ≤ n/2 := by
    apply (mul_le_mul_iff_right₀ hj).mp
    linarith only [hu,mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg n)]
  refine ⟨P \ U,sdiff_subset,?_,?_⟩
  · have hh : (P.card:ℝ) ≤ (P \ U).card + (U.card:ℝ) := by
      exact_mod_cast (show P.card ≤ (P \ U).card + U.card from card_le_card_sdiff_add_card)
    rw [hP] at hh
    linarith
  · intro y hy σ
    exact le_of_not_gt fun hh => (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨σ,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hh⟩⟩)

end Erdos89.Lattice
end
end


/- Separation -/
section
noncomputable section
open Finset NumberField Filter
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cell (K : Type) [Field K] [NumberField K] (C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (R : ℝ), 0 < R → ∀ P : Finset (𝓞 K), P ⊆ box K (C * R) →
      ∃ (A : Finset (𝓞 K)) (c : (K →+* ℂ) → ℝ), A ⊆ P ∧ b*P.card ≤ A.card ∧
      ∀ x ∈ A, ∀ σ : K →+* ℂ, |(emb σ x).re - c σ| ≤ ρ*R := by
  let M := ⌊2*C/ρ⌋₊
  let W : Finset ((K →+* ℂ) → ℕ) := Fintype.piFinset (fun _ => range (M+1))
  have hw : W.Nonempty := Fintype.piFinset_nonempty.mpr
    (fun _ => ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  refine ⟨(W.card:ℝ)⁻¹,by positivity,?_⟩
  intro R hr P hp
  let f (x : 𝓞 K) (σ : K →+* ℂ) := ⌊((emb σ x).re + C*R) / (ρ*R)⌋₊
  have hr' := mul_pos hρ hr
  have he (x) (hx : x ∈ P) (σ : K →+* ℂ) :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans (mem_box.mp (hp hx) σ))
  have hf (x) (hx : x ∈ P) : f x ∈ W := by
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [div_le_div_iff₀ hr' hρ]
    nlinarith [mul_le_mul_of_nonneg_right (he x hx σ).2 hρ.le]
  obtain ⟨v,-,hsize⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (W.card:ℝ)⁻¹ * P.card) hf hw (by rw [nsmul_eq_mul,mul_inv_cancel_left₀ hw'.ne'])
  refine ⟨P.filter (fun x => f x = v),fun σ => (v σ:ℝ)*(ρ*R)-C*R,filter_subset _ _,hsize,?_⟩
  intro x hx σ
  obtain ⟨hxx,rfl⟩ := mem_filter.mp hx
  have hh : 0 ≤ (emb σ x).re+C*R := by linarith [(he x hxx σ).1]
  have h₁ := (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg hh hr'.le))
  have h₂ := (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one (((emb σ x).re+C*R)/(ρ*R)))
  unfold f
  rw [abs_le]
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Away (r : ℝ) (v : 𝓞 K) : Prop := ∀ σ : K →+* ℂ, r ≤ ‖emb σ v‖

omit [NumberField K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Away.ne_zero {r : ℝ} {v : 𝓞 K} (h : Away r v) (hr : 0 < r)
    (σ : K →+* ℂ) : v ≠ 0 := by
  intro hv
  have hh := h σ
  simp only [hv,map_zero,norm_zero] at hh
  exact hr.not_ge hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separated (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset (𝓞 K), P.card = n → P ⊆ box K (C * scale (Module.finrank ℚ K) n) →
    ∃ A T : Finset (𝓞 K), A ⊆ P ∧ T ⊆ P ∧ Disjoint A T ∧ α * n^2 ≤ (A.card:ℝ)*T.card ∧
      ∀ x ∈ A, ∀ y ∈ T, Away (ρ * scale (Module.finrank ℚ K) n) (x-y) := by
  obtain ⟨ρ,hρ,h⟩ := outside_slabs K hc
  obtain ⟨b,hb,hcell⟩ := cell K C hρ
  refine ⟨b/2,ρ,by positivity,hρ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn' P hP hp
  let R := scale (Module.finrank ℚ K) n
  have hr : 0 < R := scale_pos _ hn'
  obtain ⟨A,c,ha,hca,hA⟩ := hcell R hr P hp
  obtain ⟨T,ht,hct,hT⟩ := hn P hP hp c
  have he (x) (hx : x ∈ A) (y) (hy : y ∈ T) : Away (ρ * R) (x-y) := by
    intro σ
    rw [map_sub]
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,abs_sub_comm]
    have hh := abs_add_le ((emb σ y).re - (emb σ x).re) ((emb σ x).re - c σ)
    rw [sub_add_sub_cancel] at hh
    linarith only [hh,hA x hx σ,hT y hy σ]
  refine ⟨A,T,ha,ht,?_,?_,he⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    have hne : Nonempty (K →+* ℂ) := Fintype.card_pos_iff.mp
      (by rw [Embeddings.card]; exact Module.finrank_pos)
    exact (he x hx x hx').ne_zero (mul_pos hρ hr) hne.some (sub_self _)
  · rw [hP] at hca
    apply le_trans _ (mul_le_mul hca hct (by positivity) (Nat.cast_nonneg _))
    exact le_of_eq (by ring)

end Erdos89.Lattice
end
end
