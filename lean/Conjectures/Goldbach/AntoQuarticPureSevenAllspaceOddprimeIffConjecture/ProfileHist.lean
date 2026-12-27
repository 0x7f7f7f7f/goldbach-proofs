import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProfileBasics

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.

section
noncomputable section
namespace Quartic7.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {D : Level} {T n m k l : ℕ} {w : Residue.Ring D}

lemma tiny.one (hr : tiny r) : r ≤ 1 := hr.2.trans (by norm_num)

lemma tiny.max_scale (hr : tiny r) (T : ℕ) (hl : l ≤ 1002) :
    ((l*mesh T:ℕ):ℝ)*step T r ≤ 1 := by
  rw [step_scale]
  exact (mul_le_mul (by exact_mod_cast hl : (l:ℝ) ≤ 1002) hr.2 hr.1.le
    (by norm_num)).trans (by norm_num)

lemma tiny.step_range (hr : tiny r) (T : ℕ) : step T r ≤ 1 :=
  (step_bound T hr.1.le).trans hr.one

lemma bins_sieve (ht : t^4 = 7) (hr : tiny r) (hv : solid v) (hl : l ≤ 1002) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y → ∀ w : Residue.Ring D,
      ∀ p ∈ digits (l*mesh T), ((bins t Y w v (step T r) p).card:ℝ) * log (Y^4) / Y^4 ≤
        2.001 * weightConstant D * vol (slab v (step T r) p) := by
  have hb := (cell_regular hv (l*r)).large ht
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [step_short hr.1 zero_lt_one,large_from_power h4 hb,large_from_power h4
    (Sieve.sharp_count ht hv hd),eventually_gt_atTop (0:ℕ)] with T hδ hg hs hT
  intro Y hY w p hp
  have hy := lt_of_lt_of_le (by positivity) hY
  have hv' := solid_corner hv (step T r) p
  have hh := hs Y hY w (logOffset (step T r) p)
    (logOffset_sq hp (step_pos T hr.1).le (hr.max_scale T hl))
    (step T r) (by simpa using hδ Y hY) (hr.step_range T)
  have hn (x) (hx : x ∈ bins t Y w v (step T r) p) : Y^2 < nval x := by
    apply hg Y hY
    rw [← step_scale T l r]
    exact slab_sub v (step_pos T hr.1).le hp ((mem_primes ht (cell_bounded hv' _) hy).mp hx).1
  refine (div_le_div_of_nonneg_right (hh hn) (by positivity : 0 ≤ Y^4)).trans ?_
  rw [weightConstant,slab,corner,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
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

lemma bins_cap (ht : t^4 = 7) (hr : tiny r) (hv : solid v)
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
  filter_upwards [large_from_power h4 h₀,large_from_power h4 h₁,bins_sieve ht hr hv hu hd,
    large_from_power h4 (eventually_gt_atTop (1:ℝ))] with T hp' hx hy ht'
  intro Y hY
  have hpos := ht' Y hY
  have hz := log_pos (one_lt_pow₀ hpos (by decide : (4:ℕ) ≠ 0))
  have hy' := zero_lt_one.trans hpos
  refine ⟨hp' Y hY,fun p h => ?_⟩
  have hu' : ((l*mesh T:ℕ):ℝ)*step T r ≤ 1002*(10:ℝ)^(-30:ℤ) := by
    rw [step_scale]
    exact mul_le_mul (by exact_mod_cast hu) hr.2 hr.1.le (by norm_num)
  have h₃ := (volume_compare hv (step_pos T hr.1).le h hu').1
  rw [step_scale] at h₃
  refine count_cap (by exact_mod_cast (hp' Y hY).card_pos) hs hc
    (div_pos hz (by positivity : 0 < Y^4)) ?_ ?_ h₃
  · rw [← mul_div_assoc]
    exact (hx Y hY).le
  rw [← mul_div_assoc]
  exact hy Y hY w p h

end Quartic7.LogGrid

end
end

section

/-! The laws obtained from the actual two prime samples satisfy the finite estimates. -/

noncomputable section
namespace Quartic7.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A B r : ℝ} {D : Level} {T n l : ℕ} {w : Residue.Ring D}

def sampleLaw (n T l : ℕ) (t A : ℝ) (w : Residue.Ring D) (v : Space) (r : ℝ) :=
  hist n (l*mesh T) (primes t (cell v (l*r)) A D w) (bins t A w v (step T r))

lemma sample_cap (ht : t^4 = 7) (hr : tiny r) (hv : solid v)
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
    ((hr.max_scale T hu).trans (by norm_num))

lemma sample_flat (ht : t^4 = 7) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      ∀ n [NeZero n], n = radix T →
        Flat n (l*sections) (depth T) (sampleLaw n T l t Y w v r) := by
  have hc : (l:ℝ)*r ≤ 1002 * (10:ℝ)^(-30:ℤ) :=
    mul_le_mul (by exact_mod_cast hu) hr.2 hr.1.le (by norm_num)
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
  apply bins_blocks ht hy hv (step_pos T hr.1) _ _ u
  refine le_trans ?_ ((hr.max_scale T hu).trans (by norm_num : (1:ℝ) ≤ 3))
  apply mul_le_mul_of_nonneg_right _ (step_pos T hr.1).le
  exact_mod_cast (show depth T ≤ l*mesh T from
    le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < sections)) (Nat.le_mul_of_pos_left _ hl))

def productLaw (n T : ℕ) [NeZero n] (t r A B : ℝ) (a b : Residue.Ring D) (v : Space) :=
  jitter (sampleLaw n T 1 t A a base r) (sampleLaw n T 1000 t B b v r)

structure PairReady (t r : ℝ) (v : Space) (T : ℕ) (A B : ℝ)
    (a b : Residue.Ring D) : Prop where
  left : (primes t (cell base r) A D a).Nonempty
  right : (primes t (cell v (1000*r)) B D b).Nonempty
  law : ∀ n [NeZero n], n = radix T → Law (productLaw n T t r A B a b v)
  moment : ∀ n [NeZero n], n = radix T →
    (n:ℝ)^4 * ∑ x, (productLaw n T t r A B a b v x)^2 ≤ 1.56

lemma pair_ready (ht : t^4 = 7) (hr : tiny r) (hv : solid v)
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

end Quartic7.LogGrid

end
end

section

/-! Each output cell has enough actual lattice points in the prescribed class. -/

noncomputable section
namespace Quartic7.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators

variable {v : Space} {t A r : ℝ} {D : Level} {T n : ℕ} {w : Residue.Ring D}

def bucket (t r : ℝ) (v : Space) (T : ℕ) (w : Residue.Ring D) (p : Digits) : Finset Quad :=
  (lattice t (slab v (step T r) p) T).filter fun x => Residue.res D x = w

lemma mem_bucket (ht : t^4 = 7) (hv : solid v) (hT : 0 < T)
    {x : Quad} {p : Digits} :
    x ∈ bucket t r v T w p ↔ (T:ℝ)⁻¹ • emb t x ∈ slab v (step T r) p ∧ Residue.res D x = w := by
  rw [bucket,mem_filter,slab,mem_lattice ht (cell_bounded (solid_corner hv _ _) _) (by positivity)]


lemma bucket_estimate (ht : t^4 = 7) (hv : solid v) (hr : tiny r) (hd : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ w : Residue.Ring D, ∀ p ∈ digits (radix T),
      vol (slab v (step T r) p) * T^4 / (idx D:ℝ) - C*(T:ℝ)^3 ≤
        (bucket t r v T w p).card := by
  obtain ⟨C,hC,h⟩ := Sieve.class_chart_count ht hv hd
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T ht w p hp
  exact ht w _ (logOffset_sq hp (step_pos T hr.1).le (hr.max_scale T (le_refl 1002)))
    _ (step_pos T hr.1) (hr.step_range T)

lemma bucket_vol (hr : tiny r) (hv : solid v) {p : Digits} (hp : p ∈ digits (radix T)) :
    0.999 * vol (cell v (1000*r)) ≤ vol (slab v (step T r) p)*(radix T:ℝ)^4 := by
  have he : (radix T:ℝ)*step T r = 1002*r := by
    simpa only [Nat.cast_ofNat,radix] using step_scale T 1002 r
  have hs : (radix T:ℝ)*step T r ≤ 1002 * (10:ℝ)^(-30:ℤ) := by
    rw [he]
    exact mul_le_mul_of_nonneg_left hr.2 (by norm_num)
  have hh := (volume_compare hv (step_pos T hr.1).le hp hs).2
  rw [he] at hh
  have hm := vol_mono_of_bounded (cell_bounded hv (1002*r))
    (cell_mono v (by linarith only [hr.1] : 1000*r ≤ 1002*r))
  have hn := cell_vol_pos hv (by linarith only [hr.1] : 0 < 1000*r)
  linarith only [hh,hm,hn]


lemma bucket_arith {C A D T V U n : ℝ}
    (hT : 1000 ≤ T) (hD : 0 < D) (hV : 0 < V)
    (hs : 0.999 * V ≤ U*n^4) (hc : (1000*C*D/V)*n^4 ≤ T)
    (hn : 0 ≤ n) (hb : U*T^4/D - C*T^3 ≤ A) :
    (2*T+1)^4 / D * V ≤ 16.2 * A * n^4 := by
  have ht : 0 < T := by linarith
  have he : (2*T+1)^4 ≤ (2.001*T)^4 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hT]) 4
  rw [div_mul_eq_mul_div,div_le_iff₀ hV] at hc
  rw [sub_le_iff_le_add,div_le_iff₀ hD] at hb
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_right he hV.le,
    mul_le_mul_of_nonneg_right hc (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_right hb (pow_nonneg hn 4),
    mul_le_mul_of_nonneg_right hs (pow_nonneg ht.le 4),mul_pos hV (pow_pos ht 4)]

theorem bucket_lower (ht : t^4 = 7) (hv : solid v) (hr : tiny r) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ w : Residue.Ring D, ∀ p ∈ digits (radix T),
      share D T * vol (cell v (1000*r)) ≤ 16.2 * (bucket t r v T w p).card * (radix T:ℝ)^4 := by
  obtain ⟨K,hK,h⟩ := bucket_estimate ht hv hr hd
  have hV := cell_vol_pos hv (by linarith only [hr.1] : 0 < 1000*r)
  have hD : 0 < (idx D:ℝ) := by exact_mod_cast idx_pos hd
  filter_upwards [eventually_ge_atTop (1000:ℕ),h,
    mesh_cube (1000*K*(idx D:ℝ)/vol (cell v (1000*r))) (by positivity)] with T hT hK' hC
  intro w p hp
  exact bucket_arith (by exact_mod_cast hT) hD hV (bucket_vol hr hv hp)
    hC (by positivity) (hK' w p hp)

end Quartic7.LogGrid
end
end
