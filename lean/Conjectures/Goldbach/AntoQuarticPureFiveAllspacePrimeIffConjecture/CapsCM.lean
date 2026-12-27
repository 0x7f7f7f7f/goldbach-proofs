import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BinsCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Uniform cell estimates for the prime histograms. -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {D : Level} {T n m k l : ℕ} {w : Residue.Ring D}

lemma bins_sieve (ht : t^4 = 5) (hr : tiny r) (hv : solid v) (hu : l ≤ 1002) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y → ∀ w : Residue.Ring D,
      ∀ p ∈ digits (l*mesh T), ((bins t Y w v (step T r) p).card:ℝ) * log (Y^4) / Y^4 ≤
        2.001 * weightConstant D * vol (slab v (step T r) p) := by
  obtain ⟨L,_,J,hJ,b,hb,d,hd',hs⟩ := Sieve.slab_shapes hr hv
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [step_short hr.pos (by norm_num : (0:ℝ) < 1),
    large_from_power h4 ((cell_regular hv (l*r)).large ht),large_from_power h4
    (Sieve.sharp_count (L:=L) ht hJ hb hd' D hd),eventually_gt_atTop (0:ℕ)] with T hl hg hw hT
  intro Y hY w p hp
  have hy := lt_of_lt_of_le (by positivity) hY
  have hv' := solid_corner hv (step T r) p
  have hsize : ((l*mesh T:ℕ):ℝ)*step T r ≤ 1002*r := by
    rw [step_scale]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hr.pos.le
  have hh := hw Y hY w (step T r) _ (by simpa using hl Y hY)
    (hs (step_pos T hr.pos) hp hsize)
  have hn (x) (hx : x ∈ bins t Y w v (step T r) p) : Y^3 < nval x := by
    apply hg Y hY
    rw [← step_scale T l r]
    exact slab_sub v (step_pos T hr.pos).le hp ((mem_primes ht (cell_bounded hv' _) hy).mp hx).1
  refine (div_le_div_of_nonneg_right (hh hn) (by positivity : 0 ≤ Y^4)).trans ?_
  rw [weightConstant,slab,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

lemma count_cap {X Y S U c z : ℝ} (hx : 0 < X) (hs : 0 < S) (hc : 0 < c)
    (hz : 0 < z) (h₁ : 0.999 * (c*S) ≤ X*z)
    (h₂ : Y*z ≤ 2.001*c*U) (h₃ : U * (m:ℝ)^4 ≤ (1+1/10^31)*S) :
    Y/X * (m:ℝ)^4 ≤ 2.004 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hz
  have ha := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (m:ℝ)^4)
  have hb := mul_le_mul_of_nonneg_left h₃ hc.le
  linarith only [h₁,ha,hb,mul_pos hc hs]

lemma bins_cap (ht : t^4 = 5) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      (primes t (cell v (l*r)) Y D w).Nonempty ∧
      ∀ p ∈ digits (l*mesh T), weight (primes t (cell v (l*r)) Y D w)
        (bins t Y w v (step T r) p) * ((l*mesh T:ℕ):ℝ)^4 ≤ 2.004 := by
  have hp : 0 < (l:ℝ)*r := mul_pos (by positivity) hr.pos
  have hs := cell_vol_pos hv hp
  have hc := weightConstant_pos hd
  have h₀ := (cell_regular hv (l*r)).count_pos ht hd hw hs
  have h₁ := ((cell_regular hv (l*r)).count_limit ht hd hw).eventually
    (lt_mem_nhds (show 0.999*(weightConstant D * vol (cell v (l*r))) <
      weightConstant D * vol (cell v (l*r)) by linarith only [mul_pos hc hs]))
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [large_from_power h4 h₀,large_from_power h4 h₁,bins_sieve ht hr hv hu hd,
    large_from_power h4 (eventually_gt_atTop (1:ℝ))] with T hp' hx hy ht'
  intro Y hY
  have hpos := ht' Y hY
  have hz := log_pos (one_lt_pow₀ hpos (by decide : (4:ℕ) ≠ 0))
  have hy' := zero_lt_one.trans hpos
  refine ⟨hp' Y hY,fun p h => ?_⟩
  have hu' : ((l*mesh T:ℕ):ℝ)*step T r ≤ 2000*r := by
    rw [step_scale]
    apply mul_le_mul_of_nonneg_right _ hr.pos.le
    exact_mod_cast (show l ≤ 2000 by omega)
  have h₃ := (volume_compare hv (step_pos T hr.pos).le h hr hu').1
  rw [step_scale] at h₃
  refine count_cap (by exact_mod_cast (hp' Y hY).card_pos) hs hc
    (div_pos hz (by positivity : 0 < Y^4)) ?_ ?_ h₃
  · rw [← mul_div_assoc]
    exact (hx Y hY).le
  rw [← mul_div_assoc]
  exact hy Y hY w p h

end Quartic5.LogGrid

end
end

section

/-! The laws obtained from the actual two prime samples satisfy the finite estimates. -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A B r : ℝ} {D : Level} {T n l : ℕ} {w : Residue.Ring D}

def sampleLaw (n T l : ℕ) (t A : ℝ) (w : Residue.Ring D) (v : Space) (r : ℝ) :=
  hist n (l*mesh T) (primes t (cell v (l*r)) A D w) (bins t A w v (step T r))

lemma sample_cap (ht : t^4 = 5) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      (primes t (cell v (l*r)) Y D w).Nonempty ∧
      ∀ n [NeZero n], n = radix T →
        Capped n (l*mesh T) (sampleLaw n T l t Y w v r) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),bins_cap ht hr hv hl hu hd hw] with T hT h
  intro Y hY
  obtain ⟨he,hw⟩ := h Y hY
  refine ⟨he,?_⟩
  intro n _ hn
  have hn' : l*mesh T ≤ n := hn.symm ▸ Nat.mul_le_mul_right (mesh T) hu
  apply hist_cap hn' _ he hw
  have hy := lt_of_lt_of_le (by positivity) hY
  simpa only [step_scale] using bins_parts ht hy hv (step_pos T hr.pos) (l*mesh T) w hr
    (by rw [step_scale]; apply mul_le_mul_of_nonneg_right _ hr.pos.le
        exact_mod_cast (show l ≤ 2000 by omega))

lemma sample_flat (ht : t^4 = 5) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      ∀ n [NeZero n], n = radix T →
        Flat n (l*sections) (depth T) (sampleLaw n T l t Y w v r) := by
  have hc : (l:ℝ)*r ≤ 2000*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show l ≤ 2000 by omega)) hr.pos.le
  have hh := bins_macro ht hv (mul_pos (by positivity : (0:ℝ) < l) hr.pos)
    hr hc (Nat.mul_pos hl (show 0 < sections by decide)) hd hw
  filter_upwards [eventually_gt_atTop (0:ℕ),large_from_power
    (by norm_num : (0:ℝ) < 0.4) hh] with T hT h
  intro Y hY n _ hn
  have hy := lt_of_lt_of_le (by positivity) hY
  have hn' : l*sections*depth T ≤ n := by
    rw [mul_assoc,hn]
    exact Nat.mul_le_mul_right _ hu
  rw [sampleLaw,mesh,← mul_assoc]
  apply hist_flat hn' _ (h Y hY)
  intro u _
  rw [← step_macro T l hl r]
  refine bins_blocks ht hy hv (step_pos T hr.pos) _ _ u hr ?_
  rw [step_macro T l hl r]
  have hls : 1 ≤ ((l*sections:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hl (show 0 < sections by decide)
  exact (div_le_self (mul_nonneg (Nat.cast_nonneg l) hr.pos.le) hls).trans hc

def productLaw (n T : ℕ) [NeZero n] (t r A B : ℝ) (a b : Residue.Ring D) (v : Space) :=
  jitter (sampleLaw n T 1 t A a unity r) (sampleLaw n T 1000 t B b v r)

structure PairReady (t r : ℝ) (v : Space) (T : ℕ) (A B : ℝ)
    (a b : Residue.Ring D) : Prop where
  left : (primes t (cell unity r) A D a).Nonempty
  right : (primes t (cell v (1000*r)) B D b).Nonempty
  law : ∀ n [NeZero n], n = radix T → Law (productLaw n T t r A B a b v)
  moment : ∀ n [NeZero n], n = radix T →
    (n:ℝ)^4 * ∑ x, (productLaw n T t r A B a b v x)^2 ≤ 1.56

lemma pair_ready (ht : t^4 = 5) (hr : tiny r) (hv : solid v)
    (hd : 0 < D) {a b : Residue.Ring D} (ha : IsUnit a) (hb : IsUnit b) :
    ∀ᶠ T : ℕ in atTop, ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B →
      PairReady t r v T A B a b := by
  filter_upwards [sample_cap (l:=1) ht hr solid_one (by decide) (by decide) hd ha,
    sample_cap (l:=1000) ht hr hv (by decide) (by decide) hd hb,
    sample_flat (l:=1000) ht hr hv (by decide) (by decide) hd hb]
    with T h₁ h₂ h₃
  intro A B hA hB
  obtain ⟨h₁,h₁'⟩ := h₁ A hA
  obtain ⟨h₂,h₂'⟩ := h₂ B hB
  refine ⟨by simpa only [Nat.cast_one,one_mul] using h₁,
    by simpa only [Nat.cast_ofNat] using h₂,?_,?_⟩
  · intro n _ hn
    exact law_jitter (h₁' n hn).1 (h₂' n hn).1
  intro n _ hn
  have hx := h₁' n hn
  rw [one_mul] at hx
  exact contract (m:=mesh T) (n:=n) (depth_pos T) rfl hn hx (h₂' n hn) (h₃ B hB n hn)

end Quartic5.LogGrid

end
end
