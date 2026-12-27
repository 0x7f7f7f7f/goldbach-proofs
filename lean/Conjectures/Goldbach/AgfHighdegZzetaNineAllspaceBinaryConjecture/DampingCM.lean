import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PayCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ShutterCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Choice of the common physical window and the final error of the three tests.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Low
open Supply

variable {T j D : ℕ} {L R a η θ ε v : ℝ}

lemma drift_bound (hL : 1 ≤ L) (hR : 1 ≤ R) (hd : R^3 ≤ D)
    (ht : 1000000*L^3 ≤ R) : drift D L R ≤ 1/L := by
  have hl := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  apply (mul_le_mul_of_nonneg_left (Mid.shutter_ratio hR hd) hl.le).trans
  field_simp
  linarith only [ht,pow_le_pow_right₀ hL (by decide : 2 ≤ 3),pow_nonneg hl.le 2]

lemma box_bound (hL : 1 ≤ L) (hR : 1 ≤ R) (hd : (D:ℝ) ≤ 2*R^3)
    (ht : 1000000*L^3 ≤ R) (he : R^19 ≤ exp (0.018*a))
    (hj : 24*(j:ℝ)^60 ≤ L) : smallBox j D a * L ≤ 1/L := by
  have hl := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  have hh : (2*(D:ℝ)+1)^6 ≤ 15625*R^18 := by
    rw [show 15625*R^18=(5*R^3)^6 by ring]
    gcongr
    linarith only [hd,one_le_pow₀ (n:=3) hR]
  rw [smallBox,windowPrice,neg_mul,exp_neg]
  calc
    _ ≤ 64*L * (15625*R^18) * (R^19)⁻¹ * L := by gcongr
    _ ≤ _ := by
      field_simp
      linarith only [ht]

lemma deletion_bound (hL : 1 ≤ L) (hv : 0 < v)
    (hc : 6561/v^2 * (log L)^6 ≤ L) (ht : log L ≤ 2*(j:ℝ)^20)
    (hj : 4 ≤ (j:ℝ)) :
    ((log L)^3)^2/v * (6561*loss j) * L ≤ v := by
  have hl := zero_lt_one.trans_le hL
  have h : loss j ≤ (L^2)⁻¹ := by
    rw [loss,exp_neg,← exp_log hl,← exp_nat_mul]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [exp_le_exp,pow_succ]
    push_cast
    linarith only [ht,mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (j:ℝ)^20)]
  calc
    _ ≤ ((log L)^3)^2/v * (6561*(L^2)⁻¹) * L := by gcongr
    _ ≤ _ := by
      field_simp at hc ⊢
      linarith only [hc]

lemma coefficient_bound (hL : 1 ≤ L) (hR : 1 ≤ R) (ht : 1000000*L^3 ≤ R)
    (hd : R^3 ≤ D ∧ (D:ℝ) ≤ 2*R^3) (he : R^19 ≤ exp (0.018*a))
    (hv : 0 < v) (hm : 1/v ≤ L) (hc : 6561/v^2 * (log L)^6 ≤ L)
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
      ∀ γ : Triple, ‖γ‖ ≤ (T:ℝ)^(1-η) → ∀ w ∈ box3 (Mid.shutter T θ), ‖prod γ w‖ ≤ T := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,Mid.shutter_fits hθ hθ' hsep,Mid.shutter_time hθ,
    hl.eventually (Mid.log_power 3 24),hl.eventually (Mid.log_power 6 (6561/v^2)),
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
      ∀ γ : Triple, ‖γ‖ ≤ (T:ℝ)^(1-η) → ∀ w ∈ box3 D, ‖prod γ w‖ ≤ T := by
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

end NineCM.Low
end

end
