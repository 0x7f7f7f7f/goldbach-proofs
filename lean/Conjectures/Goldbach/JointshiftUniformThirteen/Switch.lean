import Conjectures.Goldbach.JointshiftUniformThirteen.Weights
import Conjectures.Goldbach.JointshiftUniformThirteen.Narrow
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Switching

/-!
SPDX-License-Identifier: Apache-2.0
The reflected interval has arbitrary fixed endpoints, and the logarithmic
weights are normalized by its own prime volume.
Adapted from Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction/Switching.lean at ca30c38203.
-/

noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I)
open WuChen.Leaf (prefixMass)
open Compressed (Below bottom bottom_pos massPath mass_nn)
open Compressed.Switch
open J13.WinCount (pool mem_pool pool_lt)
open scoped Classical

namespace J13.WindowSieve.Switch
variable (u : Band) {n L p : ℕ} {y : ℝ} {xs : List ℕ}

def sampled (n L : ℕ) (xs : List ℕ) (y : ℝ) :=
  weigh u L fun m => ((samples n L xs y m).card:ℝ)

lemma pool_coprime {u : Band} (hp : p ∈ pool u L) : L.Coprime (L-p) :=
  ((Nat.coprime_self_sub_left (pool_lt hp).le).mpr
    (mem_pool.mp hp).2.2.symm).symm

lemma pool_size : ∀ᶠ L : ℕ in atTop, ∀ p ∈ pool u L, (L:ℝ)^(0.7:ℝ) ≤ p := by
  have h : ∀ᶠ L : ℕ in atTop, 100000 ≤ (L:ℝ)^(0.3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.3)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [h,eventually_gt_atTop 0] with L h hL p hp
  have hv : (L:ℝ) ≤ 100000*p := by exact_mod_cast (mem_pool.mp hp).1.1.le
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L:ℝ)^(0.7:ℝ))
  rw [← Real.rpow_add (by positivity : 0 < (L:ℝ)),show (0.3:ℝ)+0.7 = 1 by norm_num,
    Real.rpow_one] at h'
  linarith

lemma pool_meets {u : Band} (hp : p ∈ pool u L) (hb : (L:ℝ)^(0.7:ℝ) ≤ p) :
    u.A*L ≤ ((L-p:ℕ):ℝ) ∧ ((L-p:ℕ):ℝ) ≤ u.B*L ∧ Meets L (L-p) := by
  obtain ⟨⟨_,_,ha,hu⟩,hpr,_⟩ := mem_pool.mp hp
  refine ⟨ha,hu,(pool_range hp).2,?_⟩
  rwa [Nat.sub_sub_self (pool_lt hp).le, and_iff_right hpr]

lemma fiber {u : Band} (h : Marked n xs) (hp : p ∈ pool u L) (hb : (L:ℝ)^(0.7:ℝ) ≤ p) :
    (samples n L xs y (L-p)).card ≤
      ((counted L (box n L xs) ((L:ℝ)^y) u.A u.B).filter fun q =>
        L - weight q = p).card := by
  have hL : 1 ≤ L := (mem_pool.mp hp).2.1.pos.trans (pool_lt hp)
  have hm := pool_range hp
  let f (x : Fin xs.length → ℕ) : Point xs.length := (x,(L-p) / EXBrick.val x)
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ he => congrArg Prod.fst he)
  intro x hx
  obtain ⟨hs,hu⟩ := mem_filter.mp hx
  obtain ⟨hx',hd⟩ := choose_dvd h.hn hL hm.1 hs
  have hv := val_pos (h.boxed hL) hx'
  have hn := Nat.div_pos (Nat.le_of_dvd hm.1 hd) hv
  have hw : weight (f x) = L-p := Nat.mul_div_cancel' hd
  have hc : L.Coprime (f x).2 := (pool_coprime hp).of_dvd_right
    (dvd_of_mul_left_dvd (show EXBrick.val x * (f x).2 ∣ L-p from
      dvd_of_eq hw))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hx',mem_Icc.mpr ⟨hn,(Nat.div_le_self ..).trans hm.2.le⟩⟩,hu,hc,?_⟩,?_⟩
  · rw [hw]
    exact pool_meets hp hb
  · rw [hw,Nat.sub_sub_self (pool_lt hp).le]

lemma counted_le (h : Marked n xs) (y : ℝ) :
    ∀ᶠ L : ℕ in atTop, sampled u n L xs y ≤
      (1.0001/(u.B-u.A)) * Real.log L * ((counted L (box n L xs) ((L:ℝ)^y) u.A u.B).card:ℝ) := by
  filter_upwards [pool_size u,ratio_bounds u] with L hp hr
  let V := counted L (box n L xs) ((L:ℝ)^y) u.A u.B
  let f : Point xs.length → ℕ := fun q => L-weight q
  have hc : ∑ p ∈ pool u L, ((V.filter fun q => f q = p).card:ℝ) ≤ V.card := by
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hl := Real.log_natCast_nonneg L
  have hw : 0 < u.B-u.A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.000001) u.wide
  unfold sampled weigh
  calc
    _ ≤ ratio u L * ∑ p ∈ pool u L, Real.log L * ((V.filter fun q => f q = p).card:ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h' => ?_) (ratio_nn u L)
      have hpr := (mem_pool.mp h').2.1
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
        (Nat.cast_le.mpr (pool_lt h').le)) (Nat.cast_le.mpr (fiber h h' (hp p h')))
          (Nat.cast_nonneg _) hl
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hr.2.1 hl) hc
        (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma target_le (h : Marked n xs) (he : Even L) :
    target u n L xs y ≤ sampled u n L xs y := by
  apply weigh_mono
  intro p hp
  unfold I sieveSetIndicator
  split
  · rename_i hs
    have hu := sieve_rough he (pool_coprime hp) hs
    have hL : 1 ≤ L := (mem_pool.mp hp).2.1.pos.trans (pool_lt hp)
    rw [mul_one,selections]
    apply Nat.cast_le.mpr
    refine card_le_card fun x hx => mem_filter.mpr ⟨hx,?_⟩
    have hd := (choose_dvd h.hn hL (pool_range hp).1 hx).2
    intro q hq hle hdiv
    exact hu q hq hle (hdiv.trans (dvd_of_mul_left_dvd (dvd_of_eq (Nat.mul_div_cancel' hd))))
  · rw [mul_zero]
    exact Nat.cast_nonneg _

theorem price (h : Marked n xs) (hr : Residual (cost n xs) y 2 0.569) :
    Below (fun L => sampled u n L xs y)
      (fun L => 3.861/y * massPath n xs * base L) := by
  intro ε hε
  let w := u.B-u.A
  have hw : 0 < w := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.000001) u.wide
  have hy := hr.yp
  have hc : 0 ≤ 3.859*w/y := by positivity
  let e := ε*w/2
  have he : 0 < e := by unfold e; positivity
  have ht := WuChen.Leaf.prefixMass_tendsto bottom_pos h.hx h.one
  have hmain : ∀ᶠ L : ℕ in atTop,
      1.0001/w * (3.859*w/y * prefixMass n L xs + e) ≤
      3.861/y * massPath n xs + ε := by
    have hlim := ((ht.const_mul (3.859*w/y)).add_const e).const_mul (1.0001/w)
    refine hlim.eventually_le_const ?_
    change 1.0001/w * (3.859*w/y * massPath n xs + e) < _
    have hm : 0 ≤ massPath n xs / y := div_nonneg (mass_nn h.hx) hy.le
    rw [show 1.0001/w * (3.859*w/y * massPath n xs + e) =
        3.8593859*(massPath n xs / y) + 0.50005*ε by
          unfold e
          field_simp
          <;> ring,
        show 3.861/y * massPath n xs = 3.861*(massPath n xs/y) by ring]
    linarith only [hm,hε]
  filter_upwards [J13.Panes.count_upper hr xs.length u.left u.right u.wide he,
    counted_le u h y,hmain,eventually_gt_atTop 1] with L hct hle hm hL hev
  have hs := h.boxed hL.le
  have h₁ := hct hev _ hs (capped hL.le)
  have hl := Real.log_natCast_nonneg L
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fee_le n L xs) hc) (scale_nn L)
  refine hle.trans ?_
  calc
    _ ≤ 1.0001/w * Real.log L * (3.859*w/y * prefixMass n L xs * WangSieve.H L +
        e * WangSieve.H L) :=
      mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₂ _)) (by positivity)
    _ = 1.0001/w * (3.859*w/y * prefixMass n L xs + e) * base L := by
      rw [base_eq hL]
      ring
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hm (base_pos universal_half hL).le

theorem Marked.switch (h : Marked n xs) (hy : bottom ≤ y) (hgap : cost n xs + 2*y < 1) :
    Bound u n xs true y 0 (3.861/y) := by
  have hr : Residual (cost n xs) y 2 0.569 :=
    ⟨(by norm_num [bottom] : (0.00004:ℝ) ≤ bottom).trans hy, by norm_num,by norm_num,
      by linarith,omega_two⟩
  refine Compressed.Below.transfer (price u h hr)
    (fun L _ he => target_le u h he) fun L _ _ => ?_
  simp

end J13.WindowSieve.Switch
end
