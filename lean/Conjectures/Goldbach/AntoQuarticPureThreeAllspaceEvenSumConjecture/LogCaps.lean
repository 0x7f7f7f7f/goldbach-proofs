import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LogBins
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ShortSieve

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalProfile, revision 2e79e8c715 (Apache-2.0).

section

/-! Uniform cell estimates for the prime histograms. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {D : Level} {T n m k l : ℕ} {w : Residue.Ring D}


lemma tiny.scale (hr : tiny r) (l : ℕ) (hl : l ≤ 1002) :
    (l:ℝ)*r ≤ chartRadius/4 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (l:ℝ) ≤ 1002) hr.1.le).trans hr.2

lemma tiny.steps (hr : tiny r) (T l : ℕ) (hl : l ≤ 1002) :
    ((l*mesh T:ℕ):ℝ)*step T r ≤ chartRadius/4 := by
  rw [step_scale]
  exact hr.scale l hl

lemma tiny.window (hr : tiny r) (T : ℕ) {m : ℕ} (hm : m ≤ radix T) :
    (m:ℝ)*step T r ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm) (step_pos T hr.1).le)
  exact (hr.steps T 1002 le_rfl).trans (by linarith only [chartScale.small])

lemma slab_border (hv : solid v) (hδ : 0 ≤ δ) {p : Digits} (hp : p ∈ digits m)
    (ht : (m:ℝ)*δ ≤ chartRadius/4) : Border (curveCost hv) (slab v δ p) := by
  rw [slab_rect]
  refine curve_border hv hδ fun i => ?_
  unfold baseLog
  rw [←add_one_mul]
  exact ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i)
    hδ).trans ht⟩

lemma step_floors (hr : tiny r) (hv : solid v) (l : ℕ) (hl : l ≤ 1002) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      ∀ p ∈ digits (l*mesh T), Y^(-0.00005:ℝ) ≤ vol (slab v (step T r) p) := by
  let c := (1-1/10^26) * size v / covol
  have hc : 0 < c := div_pos (mul_pos (by norm_num) hv) covol_pos
  filter_upwards [step_short hr.1 (div_pos hc hr.1),step_short hr.1 zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with T h₁ h₂ hT
  intro Y hY p hp
  have h0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have h₁' : Y^(-0.00001:ℝ) ≤ c := by
    refine (h₁ Y hY).trans ((mul_le_mul_of_nonneg_left (step_bound T hr.1.le)
      (div_pos hc hr.1).le).trans ?_)
    rw [div_mul_cancel₀ _ hr.1.ne']
  have h₂' := h₂ Y hY
  rw [one_mul] at h₂'
  have hδ := (step_pos T hr.1).le
  have hh := hr.steps T l hl
  have hs : rect (baseLog (step T r) p) (step T r) ⊆ Metric.closedBall 0 chartRadius := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr ((rect_norm (rect_sub hδ hp hx)).trans
      (hh.trans (by linarith only [chartScale.positive])))
  refine le_trans ?_ (cell_squeeze v _ hδ hs).1
  calc
    Y^(-0.00005:ℝ) = Y^(-0.00001:ℝ) * (Y^(-0.00001:ℝ))^4 := by
      rw [←rpow_mul_natCast h0.le,← rpow_add h0]
      norm_num
    _ ≤ c * (step T r)^4 := mul_le_mul h₁' (pow_le_pow_left₀ (by positivity) h₂' 4)
      (by positivity) hc.le
    _ = _ := by unfold c; ring

lemma bins_sieve (ht : t^4 = 3) (hr : tiny r) (hv : solid v) (l : ℕ) (hl : l ≤ 1002) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y → ∀ w : Residue.Ring D,
      ∀ p ∈ digits (l*mesh T), ((bins t Y w v (step T r) p).card:ℝ) * log (Y^4) / Y^4 ≤
        2.001 * weightConstant D * vol (slab v (step T r) p) := by
  have hC := curveCost_pos hv
  have hb := (cell_regular hv (l*r)).large ht
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [step_floors hr hv l hl,large_from_power h4 hb,large_from_power h4
    (Sieve.sharp_count ht hC D hd),eventually_gt_atTop (0:ℕ)] with T hfloor hg hs hT
  intro Y hY w p hp
  have hy := lt_of_lt_of_le (by positivity) hY
  have hv' := solid_corner hv (step T r) p
  have hh := hs Y hY w _ (slab_border hv (step_pos T hr.1).le hp (hr.steps T l hl))
    (hfloor Y hY p hp)
  have hn (x) (hx : x ∈ bins t Y w v (step T r) p) : Y^2 < nval x := by
    apply hg Y hY
    rw [← step_scale T l r]
    exact slab_sub v (step_pos T hr.1).le hp ((mem_primes ht (cell_bounded hv' _) hy).mp hx).1
  refine (div_le_div_of_nonneg_right (hh hn) (by positivity : 0 ≤ Y^4)).trans ?_
  rw [weightConstant,slab,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

lemma count_cap {X Y S U c z : ℝ} (hx : 0 < X) (hs : 0 < S) (hc : 0 < c)
    (hz : 0 < z) (h₁ : 0.999 * (c*S) ≤ X*z)
    (h₂ : Y*z ≤ 2.001*c*U) (h₃ : U * (m:ℝ)^4 ≤ (1+1/10^24)*S) :
    Y/X * (m:ℝ)^4 ≤ 2.01 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hz
  have ha := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (m:ℝ)^4)
  have hb := mul_le_mul_of_nonneg_left h₃ hc.le
  linarith only [h₁,ha,hb,mul_pos hc hs]

lemma bins_cap (ht : t^4 = 3) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      (primes t (cell v (l*r)) Y D w).Nonempty ∧
      ∀ p ∈ digits (l*mesh T), weight (primes t (cell v (l*r)) Y D w)
        (bins t Y w v (step T r) p) * ((l*mesh T:ℕ):ℝ)^4 ≤ 2.01 := by
  have hp : 0 < (l:ℝ)*r := mul_pos (by positivity) hr.1
  have hs := cell_vol_pos hv hp
  have hc := weightConstant_pos hd
  have h₀ := (cell_regular hv (l*r)).count_pos ht hd hw hs
  have h₁ := ((cell_regular hv (l*r)).count_limit ht hd hw).eventually
    (lt_mem_nhds (show 0.999*(weightConstant D * vol (cell v (l*r))) <
      weightConstant D * vol (cell v (l*r)) by linarith only [mul_pos hc hs]))
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [large_from_power h4 h₀,large_from_power h4 h₁,bins_sieve ht hr hv l hu hd,
    large_from_power h4 (eventually_gt_atTop (1:ℝ))] with T hp' hx hy ht'
  intro Y hY
  have hpos := ht' Y hY
  have hz := log_pos (one_lt_pow₀ hpos (by decide : (4:ℕ) ≠ 0))
  have hy' := zero_lt_one.trans hpos
  refine ⟨hp' Y hY,fun p h => ?_⟩
  have hu' : ((l*mesh T:ℕ):ℝ)*step T r ≤ chartRadius/4 := by
    rw [step_scale]
    exact hr.scale l hu
  have h₃ := (volume_compare hv (step_pos T hr.1).le h hu').1
  rw [step_scale] at h₃
  refine count_cap (by exact_mod_cast (hp' Y hY).card_pos) hs hc
    (div_pos hz (by positivity : 0 < Y^4)) ?_ ?_ h₃
  · rw [← mul_div_assoc]
    exact (hx Y hY).le
  rw [← mul_div_assoc]
  exact hy Y hY w p h

end Quartic3.LogGrid

end
end

section

/-! The laws obtained from the actual two prime samples satisfy the finite estimates. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A B r : ℝ} {D : Level} {T n l : ℕ} {w : Residue.Ring D}

def sampleLaw (n T l : ℕ) (t A : ℝ) (w : Residue.Ring D) (v : Space) (r : ℝ) :=
  hist n (l*mesh T) (primes t (cell v (l*r)) A D w) (bins t A w v (step T r))

lemma sample_cap (ht : t^4 = 3) (hr : tiny r) (hv : solid v)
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
  simpa only [step_scale] using bins_parts ht hy hv (step_pos T hr.1) (l*mesh T) w
    (hr.window T (Nat.mul_le_mul_right _ hu))

lemma sample_flat (ht : t^4 = 3) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      ∀ n [NeZero n], n = radix T →
        Flat n (l*sections) (depth T) (sampleLaw n T l t Y w v r) := by
  have hc : (l:ℝ)*r ≤ chartRadius/4 :=
    hr.scale l hu
  have hh := bins_macro ht hv (mul_pos (by positivity : (0:ℝ) < l) hr.1)
    hc (Nat.mul_pos hl (show 0 < sections by decide)) hd hw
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
  refine bins_blocks ht hy hv (step_pos T hr.1) _ _ u (hr.window T ?_)
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < sections))
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1002))

def productLaw (n T : ℕ) [NeZero n] (t r A B : ℝ) (a b : Residue.Ring D) (v : Space) :=
  jitter (sampleLaw n T 1 t A a ident r) (sampleLaw n T 1000 t B b v r)

structure PairReady (t r : ℝ) (v : Space) (T : ℕ) (A B : ℝ)
    (a b : Residue.Ring D) : Prop where
  left : (primes t (cell ident r) A D a).Nonempty
  right : (primes t (cell v (1000*r)) B D b).Nonempty
  law : ∀ n [NeZero n], n = radix T → Law (productLaw n T t r A B a b v)
  moment : ∀ n [NeZero n], n = radix T →
    (n:ℝ)^4 * ∑ x, (productLaw n T t r A B a b v x)^2 ≤ 1.56

lemma pair_ready (ht : t^4 = 3) (hr : tiny r) (hv : solid v)
    (hd : 0 < D) {a b : Residue.Ring D} (ha : IsUnit a) (hb : IsUnit b) :
    ∀ᶠ T : ℕ in atTop, ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B →
      PairReady t r v T A B a b := by
  filter_upwards [sample_cap (l:=1) ht hr solid_ident (by decide) (by decide) hd ha,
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

end Quartic3.LogGrid

end
end

