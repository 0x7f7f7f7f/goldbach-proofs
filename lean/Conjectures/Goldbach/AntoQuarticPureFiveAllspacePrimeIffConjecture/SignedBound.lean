import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ScalarTransfer
import Mathlib
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SignedBlocks
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ThreeLevels
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WindowStatistics
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! The common small-prime modulus for the three low-frequency levels. -/
namespace Quartic5.Fock
open Filter Finset Real Quartic5.Field Fejer Mid Orders
open Seven (oneDegreeBand mem_oneDegreeBand mertens_oneDegreeBand)
open scoped Classical BigOperators Topology
noncomputable section


theorem small_band (z : Quad) :
    ∀ᶠ j : ℕ in atTop, 0 < (j:ℝ) ∧ 12 ≤ (j:ℝ)^20/10 ∧
      ∃ J : Finset (Ideal O),
        (∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp ((j:ℝ)^20/10) ∧ P ∉ small_forbidden z j) ∧
        (∑ P ∈ J, 1/(P.absNorm:ℝ)) ≤ 2*((j:ℝ)^20/10) ∧
        19 * log j ≤ ∑ P ∈ J, 1/(P.absNorm:ℝ) := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 20000) ht
  filter_upwards [ht'.eventually h, small_forbidden_le z,
    ht.eventually (eventually_ge_atTop (2*(C + log 2 + log 10 + log 20000 + 2))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 200000)]
    with j hmer hdel hlarge hj
  change 2*(C + log 2 + log 10 + log 20000 + 2) ≤ log j at hlarge
  have hj1 : 1 ≤ (j:ℝ) := by linarith only [hj]
  have hj0 : 0 < (j:ℝ) := zero_lt_one.trans_le hj1
  have hl : C+1 ≤ log j := by
    linarith only [hlarge,hC,log_nonneg (show (1:ℝ) ≤ 2 by norm_num),
      log_nonneg (show (1:ℝ) ≤ 10 by norm_num),log_nonneg (show (1:ℝ) ≤ 20000 by norm_num)]
  have hlog : 0 < log j := by linarith only [hl,hC]
  let r := 20000 * log j
  let s := (j:ℝ)^20/10
  have hr : 1 ≤ r := by unfold r; linarith only [hl,hC]
  have hr0 := zero_lt_one.trans_le hr
  have hs : 12 ≤ s := by
    have h1 := pow_le_pow_right₀ hj1 (show 1 ≤ 20 by decide)
    rw [pow_one] at h1
    unfold s
    linarith only [h1,hj]
  have hrs : r ≤ s := by
    have h1 := pow_le_pow_right₀ hj1 (show 2 ≤ 20 by decide)
    unfold r s
    linarith only [h1,log_le_sub_one_of_pos hj0,mul_le_mul_of_nonneg_right hj hj0.le]
  have hc : C ≤ s := by unfold r at hrs; linarith only [hl,hrs,hC]
  have he : log (s/r) = 20*log j - log 10 - (log 20000 + log (log j)) := by
    unfold s r
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by norm_num),
      log_mul (by norm_num) hlog.ne',log_pow]
    norm_num
  have ht1 : 19 * log j + C + 1 ≤ log (s/r) := by
    have hlog' := log_le_sub_one_of_pos (half_pos hlog)
    rw [log_div hlog.ne' (by norm_num)] at hlog'
    linarith only [he,hlog',hlarge]
  have ht2 : log (s/r) + C ≤ 2*s := by
    have hs0 := hr0.trans_le hrs
    have hd := div_le_self hs0.le hr
    linarith only [hc,hd,log_le_sub_one_of_pos (div_pos hs0 hr0)]
  let J := oneDegreeBand K r s \ small_forbidden z j
  have hb := abs_le.mp (hmer s hrs)
  change -(C) ≤ (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) - log (s/r) ∧
    (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) - log (s/r) ≤ C at hb
  refine ⟨hj0,hs,J,?_,?_,?_⟩
  · intro P hP
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hP
    exact ⟨Sieve.band_prime h1, ((mem_oneDegreeBand K).mp h1).2.2, h2⟩
  · have hjb : J ⊆ oneDegreeBand K r s := sdiff_subset
    refine (sum_le_sum_of_subset_of_nonneg hjb (fun _ _ _ => by positivity)).trans ?_
    change _ ≤ 2*s
    linarith only [hb,ht2]
  · have hx : (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) ≤
        (∑ P ∈ J, 1/(P.absNorm:ℝ)) + 1 := remove_band _ hdel
    linarith only [hx,ht1,hb]

theorem small_moduli (z : Quad) (hz : z ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (j:ℝ)^20 ≤ log (log T) →
      ∃ J : Finset (Ideal O), (∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) ∧
        (Fintype.card (LabelSpace J):ℝ) ≤ exp (√(√(log T))) ∧
        exp (-(∑ P ∈ J, 1/(P.absNorm:ℝ))) ≤ ((j:ℝ)^19)⁻¹ ∧
        ∀ P ∈ J, ∀ hp : Prime P, let _ := wordField P hp
          (wordResidue P hp).map z ≠ 0 ∧
          j^1000 ≤ orderOf ((wordResidue P hp).map (unitVec turn)) := by
  filter_upwards [small_band z] with j hh T hT hlog
  obtain ⟨hj,hs,J,hp,hu,hl⟩ := hh
  have hT' := show 1 < (T:ℝ) by exact_mod_cast (show 1 < T by omega)
  have hL := log_pos hT'
  have hbig : exp ((j:ℝ)^20/10) ≤ T :=
    (le_log_iff_exp_le (zero_lt_one.trans hT')).mp
      (by linarith only [log_le_sub_one_of_pos hL,hlog,hs])
  refine ⟨J, fun P hP => ⟨(hp P hP).1,Nat.cast_le.mp ((hp P hP).2.1.trans hbig)⟩,?_,?_,
    fun P hP h => small_avoid hz h (hp P hP).2.2⟩
  · apply (label_volume hs (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩) hu).trans
    rw [exp_le_exp,← le_log_iff_exp_le (by positivity),log_sqrt (by positivity),log_sqrt hL.le]
    linarith only [hlog,hs]
  · rw [exp_neg,← one_div,← one_div ((j:ℝ)^19)]
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < (j:ℝ)^19)
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat]
    exact hl

end
end Quartic5.Fock

end

section

/-! An integer scale covering the full range of large box sizes. -/

open Filter Real
namespace Quartic5.Low

theorem index_late (j₀ : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ j : ℕ, j₀ ≤ j ∧
      (j:ℝ)^20 ≤ log (log T) ∧ log (log T) ≤ 2*(j:ℝ)^20 := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 0),
    hr.eventually (eventually_ge_atTop ((max j₀ 100:ℕ):ℝ))]
    with T hT hj
  simp only [Function.comp_apply] at hT hj
  let x := log (log T)^(1/20:ℝ)
  let j := ⌊x⌋₊
  have h₁ : max j₀ 100 ≤ j := Nat.le_floor hj
  have h₂ : 100 ≤ (j:ℝ) := by exact_mod_cast (le_max_right j₀ 100).trans h₁
  have he : x^20 = log (log T) := by
    unfold x
    rw [← Real.rpow_mul_natCast hT]
    norm_num
  have hl : (j:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hu : x ≤ 101/100*(j:ℝ) := by
    have : x < (j:ℝ)+1 := Nat.lt_floor_add_one x
    linarith only [h₂,this]
  refine ⟨j,(le_max_left _ _).trans h₁,?_,?_⟩
  · rw [← he]
    gcongr
  · calc
      _ = x^20 := he.symm
      _ ≤ (101/100*(j:ℝ))^20 := by gcongr
      _ = (101/100:ℝ)^20*(j:ℝ)^20 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Quartic5.Low

end

section

/-!
Choice of the common physical window and the final error of the three tests.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Low
open Supply

variable {T j D : ℕ} {L R a η θ ε v : ℝ}

lemma drift_bound (hL : 1 ≤ L) (hR : 1 ≤ R) (hd : R^3 ≤ D)
    (ht : 10000*L^3 ≤ R) : drift D L R ≤ 1/L := by
  have hl := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  apply (mul_le_mul_of_nonneg_left (Mid.shutter_ratio hR hd) hl.le).trans
  field_simp
  linarith only [ht,pow_le_pow_right₀ hL (by decide : 2 ≤ 3),pow_nonneg hl.le 2]

lemma box_bound (hL : 1 ≤ L) (hR : 1 ≤ R) (hd : (D:ℝ) ≤ 2*R^3)
    (ht : 10000*L^3 ≤ R) (he : R^13 ≤ exp (0.018*a))
    (hj : 24*(j:ℝ)^60 ≤ L) : smallBox j D a * L ≤ 1/L := by
  have hl := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  have hh : (2*(D:ℝ)+1)^4 ≤ 625*R^12 := by
    rw [show 625*R^12=(5*R^3)^4 by ring]
    gcongr
    linarith only [hd,one_le_pow₀ (n:=3) hR]
  rw [smallBox,windowPrice,neg_mul,exp_neg]
  calc
    _ ≤ 16*L * (625*R^12) * (R^13)⁻¹ * L := by gcongr
    _ ≤ _ := by
      field_simp
      linarith only [ht]

lemma deletion_bound (hL : 1 ≤ L) (hv : 0 < v)
    (hc : 243/v^2 * (log L)^6 ≤ L) (ht : log L ≤ 2*(j:ℝ)^20)
    (hj : 4 ≤ (j:ℝ)) :
    ((log L)^3)^2/v * (243*loss j) * L ≤ v := by
  have hl := zero_lt_one.trans_le hL
  have h : loss j ≤ (L^2)⁻¹ := by
    rw [loss,exp_neg,← exp_log hl,← exp_nat_mul]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [exp_le_exp,pow_succ]
    push_cast
    linarith only [ht,mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (j:ℝ)^20)]
  calc
    _ ≤ ((log L)^3)^2/v * (243*(L^2)⁻¹) * L := by gcongr
    _ ≤ _ := by
      field_simp at hc ⊢
      linarith only [hc]

lemma coefficient_bound (hL : 1 ≤ L) (hR : 1 ≤ R) (ht : 10000*L^3 ≤ R)
    (hd : R^3 ≤ D ∧ (D:ℝ) ≤ 2*R^3) (he : R^13 ≤ exp (0.018*a))
    (hv : 0 < v) (hm : 1/v ≤ L) (hc : 243/v^2 * (log L)^6 ≤ L)
    (hf : 24*(log L)^3 ≤ L) (hi : (j:ℝ)^20 ≤ log L)
    (hu : log L ≤ 2*(j:ℝ)^20) (hj : 4 ≤ (j:ℝ)) (hp : 1536/v ≤ j) :
    coefficient j D a L R ((log L)^3) v ≤ (6*primeCap + 2)*v := by
  have hl := zero_lt_one.trans_le hL
  have hj' : 1 ≤ (j:ℝ) := by linarith only [hj]
  have hb : basePrice j v ≤ 3*v := by
    have h : 1536/(j:ℝ)^2 ≤ v := (div_le_iff₀ (by positivity)).mpr
      ((div_le_iff₀' hv).mp (hp.trans (le_self_pow₀ hj' (by decide))))
    unfold basePrice
    linarith only [h]
  have hi' : 24*(j:ℝ)^60 ≤ L := by
    rw [show 60=20*3 by rfl,pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 3)
      (by norm_num : (0:ℝ) ≤ 24)).trans hf
  have hm' : 1/L ≤ v := (div_le_iff₀ hl).mpr ((div_le_iff₀' hv).mp hm)
  have h₁ := (drift_bound hL hR hd.1 ht).trans hm'
  have h₂ := (box_bound hL hR hd.2 ht he hi').trans hm'
  have h₃ := deletion_bound hL hv hc hu hj
  rw [coefficient,add_mul _ _ L]
  have hp' := mul_le_mul_of_nonneg_right
    (show 2*v + (basePrice j v + drift D L R) ≤ 6*v by linarith only [hb,h₁]) primeCap_pos.le
  linarith only [hp',h₂,h₃]

lemma below_time (ht : 2 ≤ T) (hj : 4 ≤ (j:ℝ)) (hi : (j:ℝ)^20 ≤ log (log T)) :
    j ≤ T := by
  have ht' : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T from ht)
  exact (Nat.cast_le (α:=ℝ)).mp (by
    linarith only [le_self_pow₀ (by linarith only [hj] : 1 ≤ (j:ℝ)) (by decide : 20 ≠ 0),
      hi,log_le_sub_one_of_pos (log_pos ht'),log_le_sub_one_of_pos (zero_lt_one.trans ht')])

lemma window_late (hθ : 0 < θ) (hθ' : θ ≤ 1/10000000) (hsep : θ ≤ η/10)
    (hv : 0 < v) :
    ∀ᶠ T : ℕ in atTop, ∀ j : ℕ, 4 ≤ (j:ℝ) → 1536/v ≤ j →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      Mid.shutter T θ ≤ T ∧ coefficient j (Mid.shutter T θ) (3*log T/1000)
        (log T) ((T:ℝ)^θ) ((log (log T))^3) v ≤ (6*primeCap + 2)*v ∧
      ∀ γ : Quad, ‖γ‖ ≤ (T:ℝ)^(1-η) → ∀ w ∈ box4 (Mid.shutter T θ), ‖prod γ w‖ ≤ T := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,Mid.shutter_fits hθ hθ' hsep,Mid.shutter_time hθ,
    hl.eventually (Mid.log_power 3 24),hl.eventually (Mid.log_power 6 (243/v^2)),
    hl.eventually (eventually_ge_atTop (1/v)),hl.eventually (eventually_ge_atTop 1)]
    with T ht hd hR hf hc hm hL j hj hj' hi hu
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  exact ⟨hd.1,coefficient_bound hL (one_le_rpow hT hθ.le) hR (Mid.shutter_limits hT hθ.le)
    (Mid.shutter_damp hT hθ') hv hm hc hf hi hu hj hj',hd.2⟩

theorem price_late (hη : 0 < η) (hθ : 0 < θ) (hθ' : θ ≤ 1/10000000)
    (hsep : θ ≤ η/10) (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 → ∃ D : ℕ, D ≤ T ∧
      coefficient j D (3*log T/1000) (log T) ((T:ℝ)^θ) ((log (log T))^3) v ≤ ε ∧
      ∀ γ : Quad, ‖γ‖ ≤ (T:ℝ)^(1-η) → ∀ w ∈ box4 D, ‖prod γ w‖ ≤ T := by
  have hp := primeCap_pos
  let v := min 1 (min η (ε/(6*primeCap + 2)))
  have hv : 0 < v := by unfold v; positivity
  have he' : (6*primeCap + 2)*v ≤ ε := (le_div_iff₀' (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hℕ := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (window_late hθ hθ' hsep hv)
  refine ⟨v,hv,min_le_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop K,hℕ.eventually (eventually_ge_atTop 4),
      hℕ.eventually (eventually_ge_atTop (1536/v))] with j hk hj hj' T ht hi hu
  obtain ⟨hd,hh,hw⟩ := hK T (hk.trans (below_time ht hj hi)) j hj hj' hi hu
  exact ⟨_,hd,hh.trans he',hw⟩

end Quartic5.Low
end

end

section

/-! A common threshold for the six moment estimates. -/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Low

variable {b v : ℝ}

private lemma uniform_log (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, D*(log j)^2 ≤ j := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp ht).eventually
      ((tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop D))]
    with j hj h
  have hl := log_pos hj
  simp only [Function.comp_apply] at h
  rwa [exp_log (by positivity),le_div_iff₀ (by positivity)] at h

theorem uniform_late (hb : 0 < b) (hv : 0 < v) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      ∀ (U : Finset Quad), b*(log T)^2 ≤ U.card →
      ∀ τ : ℝ, τ ≤ ((j:ℝ)^19)⁻¹ →
      Uniform (j:ℝ) ((log (log T))^3) v (log T / U.card) τ (Fintype.card U) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (exp 20020)),
    ht.eventually (eventually_ge_atTop 64), ht.eventually (eventually_ge_atTop ((v^2)⁻¹)),
    ht.eventually (eventually_ge_atTop (12992/b)), uniform_log (4096000000/b/v^2)]
    with j hj h64 hi hd hl T hT hlow hhigh U hu τ hτ
  have hT' : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have hU : 0 < (U.card:ℝ) := lt_of_lt_of_le (by positivity) hu
  have hc : 0 < log (log T) := lt_of_lt_of_le (by positivity) hlow
  have hm : (log T / U.card)^2 * (U.card:ℝ) ≤ 1/b := by
    calc
      _ = (log T)^2/U.card := by field_simp
      _ ≤ _ := (div_le_div_iff₀ hU hb).mpr (by linarith only [hu])
  rw [Fintype.card_coe]
  refine ⟨hj,?_,?_,by positivity,hv,hi,hτ,?_,?_⟩
  · calc
      _ = (((j:ℝ)^20)^3)^2 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((2*(j:ℝ)^20)^3)^2 := by gcongr
      _ = 64*(j:ℝ)^120 := by ring
      _ ≤ j*(j:ℝ)^120 := by gcongr
      _ = _ := by ring
  · rw [one_div] at hm
    exact le_trans (by rw [div_eq_mul_inv (12992:ℝ)]; linarith only [hm]) hd
  · calc
      _ = ((log T / U.card)^2 * (U.card:ℝ)) * (4096000000*(log j)^2) := by ring
      _ ≤ (1/b) * (4096000000*(log j)^2) := by gcongr
      _ = (4096000000/b/v^2 * (log j)^2) * v^2 := by field_simp
      _ ≤ _ := by gcongr

end Quartic5.Low

end
end

section

/-!
The two ideal bands. All six choices use the same elementary scale
inequalities. S denotes the logarithm of the upper endpoint.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)

structure Size (j : ℕ) (L : ℝ) : Prop where
  large : exp 20020 ≤ (j:ℝ)
  balance : 10020+128*log j ≤ (j:ℝ)
  budget : 1000000*(j:ℝ)^110 ≤ L
  bound : log L ≤ 3*(j:ℝ)^20

structure Series (j T : ℕ) (i : Fin 3) (S : ℝ) (J : Finset Label) : Prop where
  labels : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T
  charge : ∀ P ∈ J, (j:ℝ)^22 ≤ log P.absNorm ∧ log P.absNorm ≤ S
  low : gainPow i * log j ≤ sieveB (family J)
  high : sieveB (family J) ≤ (gainPow i + 2) * log j
  left : (j:ℝ)^22 ≤ S
  right : S ≤ (j:ℝ)^105

variable {j T : ℕ} {i : Fin 3} {L S : ℝ} {J : Finset Label}
  (h : Size j L) (a : Series j T i S J)

include h

theorem Size.x : 20020 ≤ (j:ℝ) := by linarith only [h.large,add_one_le_exp 20020]

theorem Size.one : 1 ≤ (j:ℝ) := by linarith only [h.x]

theorem Size.pos : 0 < (j:ℝ) := zero_lt_one.trans_le h.one

theorem Size.lx : 20020 ≤ log j :=
  (le_log_iff_exp_le h.pos).mpr h.large

theorem Size.largeL : 1000000 ≤ L :=
  le_trans (by linarith only [one_le_pow₀ (n:=110) h.one]) h.budget

theorem Size.leL : (j:ℝ) ≤ L / 1000000 := by
  have hn := le_self_pow₀ h.one (by decide : 110 ≠ 0)
  linarith only [hn,h.budget]

theorem Size.le22 : 1000 * log L ≤ (j:ℝ)^22 := by
  have h2 : (3000:ℝ) ≤ (j:ℝ)^2 := by nlinarith only [h.x]
  have hv := mul_le_mul_of_nonneg_right h2 (pow_nonneg h.pos.le 20)
  rw [← pow_add,show 2 + 20 = (22:ℕ) by decide] at hv
  linarith only [h.bound,hv]

theorem Size.inverse : 2 * exp (-((j:ℝ)^22)) ≤ delta L j := by
  have hl : 0 < L := by linarith only [h.largeL]
  have ht : (j:ℝ)*log L ≤ 3*(j:ℝ)^21 := by
    rw [pow_succ' _ 20,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.bound h.pos.le
  have hj : 1+120*(j:ℝ)^21 ≤ (j:ℝ)^22 := by
    rw [pow_succ _ 21]
    linarith only [one_le_pow₀ (n:=21) h.one,
      mul_le_mul_of_nonneg_left h.x (pow_nonneg h.pos.le 21)]
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
    (exp_pos _).le).trans
  rw [← exp_add,delta,depth,← exp_log (pow_pos (pow_pos hl j) 40),← exp_neg,exp_le_exp,
    log_pow,log_pow]
  push_cast
  linarith only [ht,hj]

theorem Size.divisor : 10020 + 115 * log j ≤ (j:ℝ) :=
  by linarith only [h.balance,h.lx]

omit h

include a

theorem Series.prime : ∀ P ∈ J, Prime P := fun P hP => (a.labels P hP).1

theorem Series.active (p : J) : Nontrivial (family J p) :=
  Mid.family_nontrivial a.prime p

theorem Series.weight (p : J) : sieveW (family J) p ≤ 2 * exp (-((j:ℝ)^22)) := by
  rw [Mid.family_weight a.prime,exp_neg,← div_eq_mul_inv]
  apply (Sieve.cost_le_twice (a.prime _ p.property)).trans
  exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
    ((le_log_iff_exp_le (Sieve.norm_pos (a.prime _ p.property))).mp (a.charge _ p.property).1)

include h

theorem Series.width : S ≤ L/1000000 :=
  a.right.trans ((pow_le_pow_right₀ h.one (by decide : 105 ≤ 110)).trans
    (by linarith only [h.budget]))

theorem Series.lower : 1 ≤ sieveB (family J) := by
  have hh : (12:ℝ) ≤ gainPow i := by exact_mod_cast (gain_bounds i).1
  apply le_trans _ a.low
  nlinarith only [hh,h.lx]

theorem Series.upper : 2 * sieveB (family J) ≤ (j:ℝ) := by
  have hh : (gainPow i:ℝ) ≤ 62 := by exact_mod_cast (gain_bounds i).2.1
  have hp : 0 ≤ log j := log_nonneg h.one
  linarith only [a.high,h.balance,mul_le_mul_of_nonneg_right hh hp]

theorem Series.gain : (j:ℝ)^(gainPow i) ≤ exp (sieveB (family J)) := by
  have hx := exp_le_exp.mpr a.low
  rwa [exp_nat_mul,exp_log h.pos] at hx

theorem Series.exp_hi : exp (sieveB (family J)) ≤ L := by
  have hh : (gainPow i:ℝ) ≤ 62 := by exact_mod_cast (gain_bounds i).2.1
  have hp : 0 ≤ log j := log_nonneg h.one
  have hs : sieveB (family J) ≤ ((64:ℕ):ℝ)*log j := by
    push_cast
    linarith only [a.high,mul_le_mul_of_nonneg_right hh hp]
  apply (exp_le_exp.mpr hs).trans
  rw [exp_nat_mul,exp_log h.pos]
  exact (pow_le_pow_right₀ h.one (by decide : 64 ≤ 110)).trans
    (by linarith only [h.budget,h.largeL])

theorem Series.ready : Auxiliary (family J) L (L/1000) S j := by
  have h₁ := h.largeL
  have h₂ := a.upper h
  have hu : sieveB (family J) ≤ L/1000000 := by linarith only [h.leL,h₂,h₁]
  have hb : Band (family J) L j :=
    ⟨by linarith,by exact_mod_cast h.one,by linarith only [h.leL,h₁],
      by linarith,by linarith,a.exp_hi h,fun p => (a.weight p).trans h.inverse⟩
  have hm := a.lower h
  refine ⟨hb,?_,by linarith⟩
  let _ := a.active
  refine Band.scale _ hb h₁ le_rfl (by linarith) (h.le22.trans a.left)
    (by linarith only [a.width h]) ?_ (by linarith) (by linarith) ?_
  · intro p
    rw [Mid.family_charge a.prime]
    exact ⟨h.le22.trans (a.charge _ p.property).1,(a.charge _ p.property).2⟩
  apply le_trans _ (a.gain h)
  apply le_trans _ (le_self_pow₀ h.one (by have := (gain_bounds i).1; omega :
    gainPow i ≠ 0))
  linarith only [h.x]


end
end Quartic5.Low

end

section

/-! Uniform growth for the three polynomial levels and the spectral window. -/

namespace Quartic5.Low
open Real Filter
noncomputable section

lemma balance_growth {x : ℝ} (hx : 1000000 ≤ x) :
    10020 + 128 * log x ≤ x := by
  have h0 : 0 ≤ x := by linarith only [hx]
  have h := log_le_self (sqrt_nonneg x)
  rw [log_sqrt h0] at h
  nlinarith only [h,hx,sq_nonneg (sqrt x - 256),sq_sqrt h0]

lemma scale_growth {x L : ℝ} (hx : 1000000 ≤ x) (hL : 0 < L) (h : x^20 ≤ log L) :
    x^110 ≤ sqrt (sqrt L) ∧ 1000000 * sqrt (sqrt L)^2 ≤ L := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hq : x^110 ≤ sqrt (sqrt L) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_sqrt (sqrt_nonneg _),log_sqrt hL.le]
    push_cast
    linarith only [h,log_le_self hx0.le,pow_le_pow_right₀ hx1 (show 2 ≤ 20 by decide),
      mul_le_mul_of_nonneg_right hx hx0.le, hx0]
  refine ⟨hq, ?_⟩
  rw [sq_sqrt (sqrt_nonneg L)]
  have hu : x ≤ sqrt (sqrt L) := (le_self_pow₀ hx1 (by decide : 110 ≠ 0)).trans hq
  have hv := le_self_pow₀ (hx1.trans hu) (by decide : 2 ≠ 0)
  rw [sq_sqrt (sqrt_nonneg L)] at hv
  have hr := hx.trans (hu.trans hv)
  exact (mul_le_mul_of_nonneg_right hr (sqrt_nonneg _)).trans
    (by rw [← sq,sq_sqrt hL.le])

theorem growth_late {θ : ℝ} (hθ : θ ≤ 1/10000000) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      let L := log T
      let K := exp (sqrt (sqrt L))
      Size j (3*L) ∧ (j:ℝ)^110 * (T:ℝ)^θ ≤ T ∧ exp ((j:ℝ)^110) ≤ K ∧
        K ≤ exp ((3*L/1000)/1000) ∧ C ≤ L ∧ L^3 ≤ K ∧
        K^(j^25) * (2*Real.pi * (T:ℝ)^θ) ≤ exp ((3*L/1000)/1000) := by
  have hnat : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (exp 20020)),
    hnat.eventually (eventually_ge_atTop 1000000),
    hnat.eventually (eventually_ge_atTop C)] with j hj hj' hjC
  intro T hT hlo hhi
  have ht : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have ht0 := zero_lt_one.trans ht
  let L := log T
  let Q := sqrt (sqrt L)
  have hL : 0 < L := log_pos ht
  have h1 : 1 ≤ (j:ℝ) := by linarith only [hj']
  obtain ⟨hq,hb⟩ : (j:ℝ)^110 ≤ Q ∧ 1000000*Q^2 ≤ L := scale_growth hj' hL hlo
  have hjq : (j:ℝ) ≤ Q := (le_self_pow₀ h1 (by decide : 110 ≠ 0)).trans hq
  have hqs : Q ≤ Q^2 := le_self_pow₀ (h1.trans hjq) (by decide : 2 ≠ 0)
  have hpow : θ * L ≤ L/10000000 := by
    linarith only [mul_le_mul_of_nonneg_right hθ hL.le]
  refine ⟨⟨hj,balance_growth hj',?_,?_⟩,?_,exp_le_exp.mpr hq,
    exp_le_exp.mpr ?_,?_,?_,?_⟩
  · linarith only [hq,hqs,hb,hL]
  · rw [log_mul (by norm_num) hL.ne']
    have ha : 3 ≤ (j:ℝ)^20 := by
      linarith only [hj',le_self_pow₀ h1 (by decide : 20 ≠ 0)]
    linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 3),ha,hhi]
  · apply (log_le_log_iff (by positivity) ht0).mp
    rw [log_mul (by positivity) (by positivity),log_rpow ht0]
    change log ((j:ℝ)^110) + θ * L ≤ L
    linarith only [log_le_self (by positivity : 0 ≤ (j:ℝ)^110),hq,hqs,hb,hpow,hL]
  · linarith only [hb,hqs,hL]
  · linarith only [hjC,hjq,hqs,hb,hL]
  · apply (log_le_iff_le_exp (by positivity : 0 < L^3)).mp
    rw [log_pow]
    push_cast
    have hs : 6*(j:ℝ)^20 ≤ (j:ℝ)^110 := by
      have hmul := mul_le_mul_of_nonneg_right (show 6 ≤ (j:ℝ) by linarith only [hj'])
        (by positivity : 0 ≤ (j:ℝ)^20)
      rw [← pow_succ'] at hmul
      exact hmul.trans (pow_le_pow_right₀ h1 (by decide))
    linarith only [hs,hq,hhi]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_rpow ht0,Nat.cast_pow]
  have hmul := mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ h1 (by decide : 25 ≤ 110)).trans hq)
    (show 0 ≤ Q by unfold Q; positivity)
  rw [← sq] at hmul
  have hπ : log (2*Real.pi) ≤ Q^2 := by
    linarith only [log_le_self (by positivity : 0 ≤ 2*Real.pi),pi_lt_four,hj',hjq,hqs]
  linarith only [hmul,hπ,hpow,hb,hL]

end
end Quartic5.Low

end

section

/-!
Both bands are cut from the degree-one prime ideals. Removing every
prime divisor of a short nonzero displacement costs at most two in
the second Mertens sum.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)

def strip (j r : ℕ) (i : Fin 3) (D : Finset Label) :=
  oneDegreeBand Quartic5.Field.K ((j:ℝ)^r) ((j:ℝ)^(r+1+gainPow i)) \ D

def Bands (j T : ℕ) :=
  (∀ i, Series j T i (mainSize j i) (strip j 22 i ∅)) ∧
    ∀ i (D : Finset Label), (D.card:ℝ) ≤ exp ((j:ℝ)^42) →
      Series j T i (auxSize j i) (strip j 42 i D)

variable {j T r : ℕ} {C R : ℝ}

theorem strip_series (hT : 2 ≤ T) (h : Size j (3*log T))
    (hC : C + 2 ≤ log j)
    (hr : ∀ s, (j:ℝ)^r ≤ s →
      |(∑ P ∈ oneDegreeBand Quartic5.Field.K ((j:ℝ)^r) s, 1 / ((P.absNorm:ℝ)-1)) -
        log (s/(j:ℝ)^r)| ≤ C)
    (h₁ : 22 ≤ r) (h₂ : r ≤ 42)
    (i : Fin 3) (D : Finset Label) (hd : (D.card:ℝ) ≤ exp ((j:ℝ)^r)) :
    Series j T i ((j:ℝ)^(r+1+gainPow i)) (strip j r i D) := by
  let a := (j:ℝ)^r
  let b := (j:ℝ)^(r+1+gainPow i)
  let A := oneDegreeBand Quartic5.Field.K a b
  have ht : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hl : (j:ℝ)^22 ≤ a := pow_le_pow_right₀ h.one h₁
  have hm : a ≤ b := pow_le_pow_right₀ h.one (by omega)
  have hu : b ≤ (j:ℝ)^105 := pow_le_pow_right₀ h.one (by have := gain_bounds i; omega)
  have hh : b ≤ log T := by
    have hh' := hu.trans (pow_le_pow_right₀ h.one (show 105 ≤ 110 by decide))
    have hp : 0 ≤ (j:ℝ)^110 := by positivity
    linarith only [hh',h.budget,hp]
  have hs : strip j r i D ⊆ A := sdiff_subset
  have hp : ∀ P ∈ strip j r i D, Prime P := fun P hP => Sieve.band_prime (hs hP)
  have hcost := abs_le.mp (hr b hm)
  have he : log (b/(j:ℝ)^r) = ((gainPow i:ℝ)+1) * log j := by
    have hx := h.pos
    unfold b
    rw [log_div (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    ring
  rw [he] at hcost
  have hhi : sieveB (family (strip j r i D)) ≤
      ∑ P ∈ A, 1/((P.absNorm:ℝ)-1) := by
    rw [Mid.family_mass hp]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ hP _ =>
      (one_div_pos.mpr (sub_pos.mpr (Sieve.norm_one (Sieve.band_prime hP)))).le)
  have hlo : (∑ P ∈ A, 1/((P.absNorm:ℝ)-1)) ≤ sieveB (family (strip j r i D))+2 := by
    rw [Mid.family_mass hp]
    exact Fock.remove_band_weight D hd
  refine ⟨?_,?_,?_,?_,hl.trans hm,hu⟩
  · intro P hP
    have hh' := ((mem_oneDegreeBand Quartic5.Field.K).mp (hs hP)).2.2
    exact ⟨hp P hP,Nat.cast_le.mp (hh'.trans ((exp_le_exp.mpr hh).trans_eq (exp_log ht)))⟩
  · intro P hP
    obtain ⟨_,h₃,h₄⟩ := (mem_oneDegreeBand Quartic5.Field.K).mp (hs hP)
    have hpos := Sieve.norm_pos (hp _ hP)
    exact ⟨hl.trans ((le_log_iff_exp_le hpos).mpr h₃.le),(log_le_iff_le_exp hpos).mpr h₄⟩
  · unfold A a at hlo
    linarith only [hlo,hcost.1,hC]
  · unfold A a at hhi
    linarith only [hhi,hcost.2,hC]

theorem bands_late : ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → Size j (3*log T) → Bands j T := by
  obtain ⟨C,_,h⟩ := Sieve.mertens_selCost
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop R),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (C+2))] with j hj hj' T hT hL
  have ha (r : ℕ) (h₁ : 22 ≤ r) (h₂ : r ≤ 42) :=
    strip_series (r:=r) hT hL hj' (hR _ (hj.trans (le_self_pow₀ hL.one (by omega :
      r ≠ 0)))) h₁ h₂
  exact ⟨fun i => ha 22 le_rfl (by decide) i ∅ (by simp [exp_pos _ |>.le]),
    ha 42 (by decide) le_rfl⟩


end
end Quartic5.Low

end

section

/-!
The union of ideal divisors is taken over all short words, not only
over a fixed even moment. The reciprocal weight lost is negligible
already at the bottom endpoint of the second band.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)
open Orders
open Mid (avoidWords wordVal word_eq)

variable {T N n j : ℕ} {L R : ℝ} {U : Finset Quad} {z : Quad}

def allDivisors (z : Quad) (U : Finset Quad) (j : ℕ) :=
  (range (202*j^21+1)).biUnion (avoidWords z U)

theorem short_charge (h : Size j L) :
    ((202*j^21+1:ℕ):ℝ) * (L^3)^(202*j^21) * L^2 ≤ exp ((j:ℝ)^42) := by
  have hl : 1 ≤ L := by linarith only [h.largeL]
  have hs := log_nonneg hl
  have hp : 0 < L := by linarith
  push_cast
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_one_le_exp (202*(j:ℝ)^21)) (by positivity : 0 ≤ (L^3)^(202*j^21)))
    (by positivity : 0 ≤ L^2)).trans
  have eh (n : ℕ) : L^n = exp (n*log L) := by rw [exp_nat_mul,exp_log hp]
  rw [eh 3,eh 2,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  have hh : log L ≤ 3*(j:ℝ)^41 :=
    h.bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 20 ≤ 41))
      (by norm_num))
  have h₁ : (j:ℝ)^21 * log L ≤ 3*(j:ℝ)^41 := by
    apply (mul_le_mul_of_nonneg_left h.bound (by positivity : 0 ≤ (j:ℝ)^21)).trans
    rw [mul_left_comm,← pow_add]
  have h₂ := pow_le_pow_right₀ h.one (by decide : 21 ≤ 41)
  rw [pow_succ (j:ℝ) 41]
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left h.x (pow_nonneg h.pos.le 41),
    pow_nonneg h.pos.le 41]

theorem word_length (h : Size j L) : 202*j^21 ≤ j^110 := by
  have hx : 202 ≤ j := by exact_mod_cast (by linarith only [h.x] : (202:ℝ) ≤ j)
  apply (Nat.mul_le_mul_right _ hx).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem word_fits (h : Size j L) (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T)
    (hn : n ≤ 202*j^21) : (n:ℝ)*R ≤ T := by
  apply le_trans _ hR
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.trans (word_length h)) hr

def Few (T : ℕ) :=
  ∀ x : Quad, x ≠ 0 → ‖x‖ ≤ T →
    ((primeDivisors (ofQuad x)).card:ℝ) ≤ (3*log T)^2

theorem all_divisors_le (h : Size j (3*log T)) (hU : (U.card:ℝ) ≤ (3*log T)^3)
    (hu : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R)
    (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T) (hf : Few T) :
    ((allDivisors z U j).card:ℝ) ≤ exp ((j:ℝ)^42) := by
  unfold allDivisors
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (short_charge h)
  rw [mul_assoc]
  let f := ((3*log T)^3)^(202*j^21) * (3*log T)^2
  apply le_trans (b:=∑ _ ∈ range (202*j^21+1), f)
  · refine sum_le_sum fun n hn => ?_
    have hk : n ≤ 202*j^21 := Nat.le_of_lt_succ (mem_range.mp hn)
    apply (Mid.avoid_card z hu (word_fits h hr hR hk) hf).trans
    have hs : 1 ≤ 3 * log T := by linarith only [h.largeL]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hU n).trans
      (pow_le_pow_right₀ (one_le_pow₀ hs) hk)) (sq_nonneg _)
  rw [sum_const,card_range,nsmul_eq_mul]

theorem clean_of_strip (i : Fin 3) {P : Label}
    (h : P ∈ strip j 42 i (allDivisors z U j)) (hn : n ≤ 202*j^21) :
    P ∉ avoidWords z U n := by
  intro he
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hn),he⟩)


end
end Quartic5.Low

end

section

/-!
The concrete step system and its compatibility with the residue maps
and the auxiliary ideal lines.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)

variable {T N j n : ℕ} {J A : Finset Label} {z : Quad} {U : Finset Quad}
  {R L : ℝ}

def system (N : ℕ) (U : Finset Quad) (z : Quad) (J : Finset Label) :
    Steps (Grid N) (LabelSpace J) U :=
  ⟨fun u => u.val, (reduce N).comp (leftMul z), (labelMap J).comp (leftMul z)⟩

theorem system_freq (x : Quad) :
    (system N U z J).freq x = reduce N (Quartic5.prod x z) := by
  rw [Quartic5.prod_comm]
  rfl

theorem system_tag (x : Quad) :
    (system N U z J).tag x = labelMap J (Quartic5.prod x z) := by
  rw [Quartic5.prod_comm]
  rfl

theorem system_sym (hs : ∀ u ∈ U, -u ∈ U) : (system N U z J).Symmetric :=
  ⟨{ toFun := fun x => ⟨-x.val,hs _ x.property⟩
     invFun := fun x => ⟨-x.val,hs _ x.property⟩
     left_inv := fun _ => Subtype.ext (neg_neg _)
     right_inv := fun _ => Subtype.ext (neg_neg _) },fun _ => rfl⟩

theorem system_word (w : Fin n → U) :
    (system N U z J).freq ((system N U z J).total w) =
      reduce N (wordVal z w) := by
  rw [system_freq,word_eq]
  rfl

theorem system_nowrap (hN : T < N) (hz : z ≠ 0)
    (hu : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R)
    (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T) :
    (system N U z J).NoWrap (j^110) := by
  intro n hn w hw
  rw [system_word] at hw
  have hh : ‖wordVal z w‖ < (N:ℝ) := by
    have h₀ : (T:ℝ) < (N:ℝ) := Nat.cast_lt.mpr hN
    have h₁ : (n:ℝ) ≤ (j:ℝ)^110 := by exact_mod_cast hn
    apply lt_of_le_of_lt _ h₀
    apply (Mid.word_bound z hu w).trans
    exact (mul_le_mul_of_nonneg_right h₁ hr).trans hR
  exact Mid.word_zero hz w (small_eq_zero hh hw)

variable [NeZero N]

def quotient (N : ℕ) [NeZero N] (J : Finset Label) : Grid N →+ LabelSpace J where
  toFun ξ i := residues N J i ξ
  map_zero' := by funext i; exact map_zero _
  map_add' ξ ψ := by funext i; exact map_add _ _ _

theorem label_factor (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) (x : Quad) :
    labelMap J x = quotient N J (reduce N x) := by
  funext i
  exact (Mid.gridMap_small hn (hJ _ i.property).1 (hJ _ i.property).2 x).symm

theorem system_compatible (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) :
    (system N U z J).Compatible (fun χ => χ.compAddMonoidHom (quotient N J)) := by
  intro ξ u
  rw [system_freq,system_tag,label_factor hn hJ,AddChar.compAddMonoidHom_apply]

theorem system_rare (h : Size j L)
    (ha : Residues (family A) (residues N A) T L)
    (hu : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R)
    (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T) :
    Rare (family A) (residues N A) (system N U z J) (202*j^21) L := by
  intro n hn w hw
  rw [system_word] at hw ⊢
  exact ha.divisors _ (fun he => hw (by rw [he,map_zero]))
    ((Mid.word_bound z hu w).trans (word_fits h hr hR hn))

theorem system_clear (hn : T.factorial ∣ N) (i : Fin 3)
    (ha : ∀ P ∈ A, Prime P ∧ P.absNorm ≤ T)
    (hA : A = strip j 42 i (allDivisors z U j)) :
    Clear (family A) (residues N A) (system N U z J) (202*j^21) := by
  intro p n hm w hw
  rw [system_word] at hw ⊢
  have hp : p.val ∈ strip j 42 i (allDivisors z U j) := by rw [← hA]; exact p.property
  have hc := clean_of_strip i hp hm
  change Mid.gridMap N p.val (reduce N (wordVal z w)) ≠ 0
  rw [Mid.gridMap_small hn (ha _ p.property).1 (ha _ p.property).2,
    Ne,Mid.word_clean (ha _ p.property).1 hc]
  exact fun he => hw (by rw [he,map_zero])


end
end Quartic5.Low

end

section

/-! Verification of the matrix symbol growth hypotheses. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)

structure RangeControl (j T : ℕ) (R K : ℝ) : Prop where
  size : Size j (3*log T)
  reach : (j:ℝ)^110*R ≤ T
  high : exp ((j:ℝ)^110) ≤ K
  low : K ≤ exp ((3*log T/1000)/1000)
  room : (log T)^3 ≤ K
  move : K^(j^25)*(2*Real.pi*R) ≤ exp ((3*log T/1000)/1000)
  nonneg : 0 ≤ R

variable {j T N : ℕ} {c v α τ R K S : ℝ}
  {U : Finset Quad} {J : Finset Label} {z : Quad} {M : Test}
  (r : RangeControl j T R K)

include r

theorem RangeControl.pay : (j:ℝ)^110+1 ≤ K :=
  (add_one_le_exp _).trans r.high

theorem RangeControl.large : 2 ≤ K :=
  (by linarith only [one_le_pow₀ (n:=110) r.size.one] : 2 ≤ (j:ℝ)^110+1).trans r.pay

theorem RangeControl.log_bound : 1 ≤ log T := by linarith only [r.size.largeL]

theorem RangeControl.budget : log T ≤ K :=
  (le_self_pow₀ r.log_bound (by decide : 3 ≠ 0)).trans r.room

theorem RangeControl.exp_bound (hs : S ≤ (j:ℝ)^105) :
    exp (5*(j:ℝ)*S) ≤ K := by
  apply le_trans _ r.high
  rw [exp_le_exp]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 5*(j:ℝ))).trans
  have hj := r.size.one
  rw [mul_assoc,← pow_succ']
  apply (mul_le_mul_of_nonneg_right (by linarith only [r.size.x] : 5 ≤ (j:ℝ))
    (by positivity : 0 ≤ (j:ℝ)^(105+1))).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hj (by decide)

theorem RangeControl.envelope (h : Envelope M j) (hk : M.k = j^21) :
    M.Limited K := by
  have hx := r.size.one
  have hkl : (j:ℝ)^110 ≤ K := by linarith only [r.pay]
  refine ⟨r.large,?_,?_,?_,h.level,?_⟩
  · rw [hk,Nat.cast_pow]
    exact (add_le_add (pow_le_pow_right₀ hx (by decide : 21 ≤ 110)) le_rfl).trans r.pay
  · have hh := (one_le_pow₀ hx).trans h.radius
    nlinarith only [hh,M.radius]
  · apply le_trans _ hkl
    rw [← sq_le_sq₀ M.radius (by positivity),← pow_mul]
    exact h.radiusUp.trans (pow_le_pow_right₀ hx (by decide))
  · have hh : M.v⁻¹ ≤ (j:ℝ) := by
      rw [← sq_le_sq₀ (inv_nonneg.mpr M.level) r.size.pos.le,inv_pow]
      exact h.inverse.trans (le_self_pow₀ hx (by decide))
    exact hh.trans ((le_self_pow₀ hx (by decide : 110 ≠ 0)).trans hkl)

theorem RangeControl.degree (h : Envelope M j) (hk : M.k = j^21) :
    M.maskDegree ≤ j^25 := by
  have hj : 20020 ≤ j := by exact_mod_cast r.size.x
  have hj' : 1 ≤ j := by omega
  have hm : 1 ≤ j^21 := one_le_pow₀ hj'
  apply le_trans _ (Nat.pow_le_pow_right hj' (by decide : 22 ≤ 25))
  rw [Test.maskDegree,Test.bandDegree,h.exponent,hk,pow_succ j 21]
  have hq := Nat.mul_le_mul_left (j^21) hj
  omega

variable [NeZero N]

theorem RangeControl.frame (hu : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R)
    (hs : ∀ u ∈ U, -u ∈ U) (hd : (U.card:ℝ) ≤ (log T)^3)
    (hn : U.Nonempty) (hh : (Fintype.card (LabelSpace J):ℝ) ≤ K)
    (h : Envelope M j) (hk : M.k = j^21) :
    Frame (system N U z J) (log T/U.card) K (2*Real.pi*R/N) (3*log T/1000) M := by
  have hl := r.log_bound
  have hr := r.nonneg
  have hd' : 1 ≤ (U.card:ℝ) := by exact_mod_cast hn.card_pos
  have hL : 0 ≤ log T := by linarith
  have hα : 0 ≤ log T / U.card := by positivity
  refine ⟨system_sym hs,hα,?_,r.envelope h hk,?_,hh.trans r.low,?_⟩
  · rw [h.exponent]
    exact Nat.mul_pos (by decide) M.pos
  · intro i
    refine ⟨r.large,by positivity,hh,?_,?_,?_⟩
    · rw [Fintype.card_coe]
      exact hd.trans r.room
    · rw [abs_of_nonneg hα]
      exact (div_le_self hL hd').trans r.budget
    · intro u
      rw [system_freq]
      apply (Fock.step_small _ _).trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu u.val u.property) (by positivity)) (by positivity)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ r.move
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [r.large])
    (r.degree h hk)) (by positivity)


end
end Quartic5.Low

end

section

/-!
Instantiate all three pairs of ideal bands on the same set of
physical coordinates. Only the second bands exclude word divisors.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)

def survival (J : Finset Label) := exp (-(∑ P ∈ J, 1/(P.absNorm:ℝ)))

structure Ready (N T j q : ℕ) [NeZero N] (U : Finset Quad) (z γ γinv : Quad)
    (J : Finset Label) (c v R K t : ℝ) : Prop where
  scales : RangeControl j T R K
  band : Bands j T
  uniform : Uniform j c v (log T/U.card) (survival J) (Fintype.card U)
  residue : ∀ {D : Finset Label}, (∀ P ∈ D, Prime P ∧ P.absNorm ≤ T) →
    Fock.Residues (family D) (residues N D) T (3*log T)
  labels : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T
  dimension : (Fintype.card (LabelSpace J):ℝ) ≤ K
  few : Few T
  modulus : T.factorial ∣ N
  larger : 4*T < N
  nonzero : z ≠ 0
  unit : (normForm γ).natAbs = 1
  inverse : Quartic5.prod γinv γ = one
  neg : ∀ u ∈ U, -u ∈ U
  nonempty : U.Nonempty
  upper : (U.card:ℝ) ≤ (log T)^3
  small : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R
  window : Word.Window t q (fun u : U => u.val)
  scale : Word.scaleGood t q
  budget : Word.Budget (j^110) q (j^22) (Fintype.card U)

variable {T N j q D : ℕ} [NeZero N] {U : Finset Quad} {z γ γinv : Quad}
  {J : Finset Label} {c v R K t : ℝ}
  (h : Ready N T j q U z γ γinv J c v R K t)
  {B : Finset (LabelSpace J)}

def Works (N T j D : ℕ) [NeZero N] (U : Finset Quad) (z γ γinv : Quad)
    (J : Finset Label) (c v : ℝ) (B C : Finset (LabelSpace J)) (i : Fin 3) :=
  let f := vecWork γ γinv (restricted T γinv C) (labelMap J)
  avQ T (box4 D) f ((system N U z J).detect (log T/U.card) B c (threshold j v i) ^ 2) ≤
    price j i * avMass N T (box4 D) f + 2*expense (3*log T/1000) (box4 D)

include h

theorem Ready.back_unit : (normForm γinv).natAbs = 1 := by
  have hm := congrArg (fun x => (normForm x).natAbs) h.inverse
  simpa [norm_prod,Int.natAbs_mul,h.unit] using hm

theorem Ready.nowrap : (system N U z J).NoWrap (j^110) :=
  system_nowrap (by have := h.larger; omega) h.nonzero h.small h.scales.nonneg h.scales.reach

theorem Ready.stripBound :
    ((allDivisors z U j).card:ℝ) ≤ exp ((j:ℝ)^42) := by
  apply all_divisors_le h.scales.size _ h.small h.scales.nonneg h.scales.reach h.few
  apply h.upper.trans
  have ht := h.scales.log_bound
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem Ready.single (D : ℕ) (i : Fin 3)
    (h₀ : Six (system N U z J) h.uniform.plan (log T/U.card) B) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ loss j*Fintype.card (LabelSpace J) ∧
      ∀ C' ⊆ C, Works N T j D U z γ γinv J c v B C' i := by
  let A := strip j 22 i ∅
  let A' := strip j 42 i (allDivisors z U j)
  let X := system N U z J
  have hA : Series j T i (mainSize j i) A := h.band.1 i
  have hA' : Series j T i (auxSize j i) A' := h.band.2 i _ h.stripBound
  let _ := hA.active
  let _ := hA'.active
  let _ : Nonempty U := h.nonempty.to_subtype
  have hR := h.scales
  have hq := h.residue hA.labels
  have hq' := h.residue hA'.labels
  have hF := hA.ready hR.size
  have hG := hA'.ready hR.size
  let p := h.uniform.plan
  have hx := hR.frame (N:=N) h.small h.neg h.upper h.nonempty h.dimension
    (h.uniform.env (p.spec i false)) (p.short i)
  have hτ := system_compatible (U:=U) (z:=z) h.modulus h.labels
  have hr := system_rare (J:=J) hR.size hq h.small hR.nonneg hR.reach
  have hc := system_clear (z:=z) (J:=J) (U:=U) h.modulus i hA'.labels (j:=j) rfl
  obtain ⟨C,hCB,hcard,hpair⟩ := layer X p (family A) (family A') (residues N A)
    (residues N A') i hF hG (hR.exp_bound hA.right) (hR.exp_bound hA'.right)
    hx hτ h.nowrap h.window h.scale h.budget hr hc (hA.lower hR.size) hA.weight
    hR.size.bound hR.size.divisor h.uniform h₀
  refine ⟨C,hCB,hcard,fun C' hC' => ?_⟩
  apply av_pair (family A) (residues N A) (family A') (residues N A')
    hF hG rfl hq hq' (hpair C' hC') h.inverse
    (A:=restricted T γinv C') (Y:=labelMap J) (W:=box4 D) (i:=i)
  · exact h.back_unit
  · intro k x hx'
    exact hits_no_label h.modulus hA.labels h.inverse h.unit k x (restricted_sub _ _ _ hx')
  · intro k x hx'
    exact hits_no_label h.modulus hA'.labels h.inverse h.unit k x (restricted_sub _ _ _ hx')
  · exact restricted_mem _ _ _
  · exact hR.size.pos
  · exact hA.gain hR.size
  · exact hA'.gain hR.size

theorem Ready.collect (D : ℕ) (hb : B ⊆ allowed J)
    (h₁ : ((allowed J \ B).card:ℝ) ≤ 6*loss j*Fintype.card (LabelSpace J))
    (h₀ : Six (system N U z J) h.uniform.plan (log T/U.card) B) :
    ∃ C ⊆ B, ((allowed J \ C).card:ℝ) ≤ 9*loss j*Fintype.card (LabelSpace J) ∧
      AllCosts (system N U z J) j T (3*log T/1000) c v (log T/U.card) B (box4 D)
        (vecWork γ γinv (restricted T γinv C) (labelMap J)) := by
  exact three_select _ _ (fun i C => Works N T j D U z γ γinv J c v B C i) hb h₁
    (fun i => h.single D i h₀)


end
end Quartic5.Low

end

section

/-!
The initial compression at small prime ideals. The rotation by the
centre of the piece fixes the sign in the actual vector packets.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)
open CubicCount
open Fejer (unitVec turn unitVec_norm)

variable {T N j q D : ℕ} [NeZero N] {U : Finset Quad} {z γ γinv : Quad}
  {J : Finset Label} {c v R K t : ℝ}
  (h : Ready N T j q U z γ γinv J c v R K t)

structure Origin (j q : ℕ) (t : ℝ) (U : Finset Quad) (z : Quad) (J : Finset Label) : Prop where
  room : (j^110+2)^6 * (33275*q^2) ≤ Fintype.card U * j^1000
  size : ∀ i, 2*((j^1000:ℕ):ℝ)*|Word.logAt t i (unitVec turn)| ≤ q
  order : ∀ P ∈ J, ∀ hp : Prime P, let _ := wordField P hp
    (wordResidue P hp).map z ≠ 0 ∧ j^1000 ≤ orderOf ((wordResidue P hp).map (unitVec turn))

theorem reciprocal_labels (hp : ∀ P ∈ J, Prime P) :
    exp (-(reciprocalSum (family J))) = survival J := by
  simp only [reciprocalSum,survival,family,Mid.field_card (hp _ (Subtype.property _)),one_div]
  rw [univ_eq_attach J,sum_attach J (fun P => ((P.absNorm:ℝ))⁻¹)]

include h

theorem Ready.mass : 0 < reciprocalSum (family J) := by
  have hx : (1:ℝ) < j := by linarith only [h.scales.size.x]
  have hu : exp (-(reciprocalSum (family J))) < 1 := by
    rw [reciprocal_labels (fun P hP => (h.labels P hP).1)]
    exact h.uniform.sparse.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx (by decide)))
  simpa only [exp_lt_one_iff,neg_lt_zero] using hu

theorem Ready.dimension_le (hT : 2 ≤ T) : Fintype.card (LabelSpace J) ≤ T := by
  have hl := h.scales.log_bound
  apply Nat.cast_le.mp (h.dimension.trans (h.scales.low.trans _))
  exact (exp_le_exp.mpr (by linarith : 3*log T/1000/1000 ≤ log T)).trans_eq
    (exp_log (by exact_mod_cast (show 0 < T by omega) : (0:ℝ) < T))

theorem Ready.initial (o : Origin j q t U z J) :
    ∃ B ⊆ allowed J, ((allowed J \ B).card:ℝ) ≤ 6*loss j*Fintype.card (LabelSpace J) ∧
      Six (system N U z J) h.uniform.plan (log T/U.card) B := by
  let _ : Nonempty U := h.nonempty.to_subtype
  have hp (i : J) := (h.labels _ i.property).1
  let _ : ∀ i : J, Field (family J i) := fun i => wordField _ (hp i)
  let ρ : ∀ i : J, Word.Residue (family J i) := fun i => wordResidue _ (hp i)
  let X := system N U z J
  have hs : Word.Suitable X.val ρ z t q (j^22) (j^110) (j^1000) (unitVec turn) := by
    refine ⟨h.window,h.scale,h.budget,?_,?_,pow_pos h.uniform.plan.one _,o.room⟩
    · intro i
      exact ⟨unitVec_norm _,o.size,(o.order _ i.property (hp i)).2⟩
    · exact fun i => (o.order _ i.property (hp i)).1
  have htag (x : U) : X.tag (X.val x) = Word.tags ρ z X.val x := rfl
  have hu := h.uniform
  have ha : 0 ≤ log T / U.card := div_nonneg (zero_le_one.trans h.scales.log_bound) (by positivity)
  rw [← reciprocal_labels (fun P hP => (h.labels P hP).1)] at hu
  exact six_select h.uniform.plan X ha h.nowrap htag hs h.mass hu

theorem Ready.result (o : Origin j q t U z J) (hT : 2 ≤ T)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (hD : D ≤ T) (hW : ∀ w ∈ box4 D, ‖Quartic5.prod γ w‖ ≤ T)
    (hP : ((thinBox T).card:ℝ) ≤ primeCap * (volume T / log T)) :
    |response N (Piece.shift γ U) (thinBox T) z (log T) c| ≤
      coefficient j D (3*log T/1000) (log T) R c v * (volume T/log T) := by
  obtain ⟨B,hb,h₀,h₁⟩ := h.initial o
  obtain ⟨C,hcb,hcard,hcost⟩ := h.collect D hb h₀ h₁
  exact physical h.uniform.plan (system_sym h.neg) (fun _ => rfl) system_freq system_tag
    (label_factor h.modulus h.labels) h.inverse h.unit h.back_unit hv hc
    h.larger hD h.modulus hW h.small h.scales.nonneg (zero_lt_one.trans_le h.scales.log_bound)
    hP h.labels (h.dimension_le hT) hcb hcard hcost


end
end Quartic5.Low

end

section

/-!
The signed low-frequency contribution of each normalized unit piece.
The choices of the compression, bands and auxiliary grid are made
under the original prime-box quantifiers.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open Quartic5.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)
open Fejer (unitVec turn)

variable {t b C η θ : ℝ} {z : Quad}

theorem signed (hb : 0 < b) (hη : 0 < η) (hθ : 0 < θ)
    (hsmall : θ ≤ 1 / 10000000) (hsep : θ ≤ η/10) (hz : z ≠ 0) :
    Blend.LowResult t b C η θ z := by
  intro ε hε
  obtain ⟨v,hv,hv',hp⟩ := price_late hη hθ hsmall hsep hε
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp (hp.and ((growth_late hsmall C).and
    ((room_late hb t (unitVec turn)).and ((uniform_late hb hv).and
    ((small_moduli z hz).and bands_late)))))
  filter_upwards [index_late j₀,Mid.divisors_late,Mid.residues_late,thin_upper,
    eventually_ge_atTop 2] with T hj' hdiv hres hP hT
  intro q γ U hu N inst hN hn
  obtain ⟨j,hj₀,hl,hr⟩ := hj'
  obtain ⟨hprice,hgrowth,hroom,hu',hmod,hbands⟩ := hj j hj₀
  obtain ⟨D,hD,hcost,hW⟩ := hprice T hT hl hr
  obtain ⟨hsize,hreach,he₁,he₂,hC,hh,hmove⟩ := hgrowth T hT hl hr
  obtain ⟨hbud,hroom',hlog⟩ := hroom T hT hl hr hu
  obtain ⟨J,hJ,hcard,hsurv,ho⟩ := hmod T hT hl
  obtain ⟨δ,hδ,_⟩ := inverse_exists hu.center
  let κ := exp (sqrt (sqrt (log T)))
  have hL : 0 < log T := by linarith only [hsize.largeL]
  have hU : 0 < (U.card:ℝ) := lt_of_lt_of_le (by positivity) hu.lower
  have hc : (log (log T))^3 ≤ 8*(j:ℝ)^60 := by
    apply (pow_le_pow_left₀ (by exact le_trans (by positivity) hl) hr 3).trans
    rw [mul_pow,← pow_mul]
    norm_num
  have hu₃ : (U.card:ℝ) ≤ (log T)^3 := by
    apply hu.upper.trans
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  have hdata : Ready N T j q U z γ δ J ((log (log T))^3) v ((T:ℝ)^θ) κ t :=
    ⟨⟨hsize,hreach,he₁,he₂,hh,hmove,by positivity⟩,hbands T hT hsize,
      hu' T hT hl hr U hu.lower _ hsurv,(fun ha => hres hn ha),hJ,hcard,hdiv,hn,
      by omega,hz,hu.center,hδ,hu.neg,card_pos.mp (Nat.cast_pos.mp hU),hu₃,hu.small,
      hu.window,hu.scale,hbud⟩
  have horig : Origin j q t U z J := ⟨hroom',hlog,ho⟩
  exact (hdata.result horig hT hv' hc hD (hW γ hu.bound) hP).trans
    (mul_le_mul_of_nonneg_right hcost (div_nonneg (volume_pos T).le hL.le))


end
end Quartic5.Low

end
