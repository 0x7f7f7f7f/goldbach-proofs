import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.MainCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from TestBound and SpectralLink in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace NineCM.Supply
open Fejer Orders Balance Edge

def Upper (t η δ a : ℝ) (z : Triple) (m E : ℕ) [NeZero E] [DecidableEq (Residue.Ring m)] :=
  ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
    ∀ j : Extreme.Ticket E, ∀ x : Residue.Ring m, IsUnit x →
      charge (Extreme.toll t η δ z E T j)
        (Edge.wave (N:=N) (Cell.part (Residue.res m) (primeBox T) x)) ≤ (2-100*a)*budget m T

def UpperResult (t : ℝ) (z : Triple) :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1/1000 ∧ ∀ η : ℝ, regular η → 1000*η ≤ a →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∀ᶠ R : ℕ in atTop, ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
       [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
       Upper t η δ a z (mainModulus R) (exponent R)

end NineCM.Supply
end

section

/-! The high energy estimate cannot be saturated if the test measure has a small discrepancy on the selected frequencies. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Balance
variable {Δ : Type*} [Fintype Δ]

lemma norm_gap_sq (z w : ℂ) : ‖z-w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
  linarith only [h,sq_nonneg (‖z‖-‖w‖)]

lemma two_parts (W : Finset Δ) (A D : Δ → ℂ) {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    -2*mixed A D ≤
      s⁻¹ * energy A + s * (𝔼 i, if i ∈ W then ‖D i‖^2 else 0) +
      q⁻¹ * (𝔼 i, if i ∈ W then (0:ℝ) else ‖A i‖^2) + q * energy D := by
  have haux (i : Δ) (v : ℝ) (hv : 0 < v) :
      -2*pair (A i) (D i) ≤ v⁻¹ * ‖A i‖^2 + v * ‖D i‖^2 := by
    have he := pair_point (A i) (D i) (inv_pos.mpr hv) 1 zero_le_one
    rw [inv_inv,one_pow,one_mul,mul_one] at he
    linarith only [he,neg_le_abs (pair (A i) (D i))]
  unfold energy mixed
  simp only [mul_expect,← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  split
  · linarith only [haux i s hs,mul_nonneg hq.le (sq_nonneg ‖D i‖)]
  · linarith only [haux i q hq,mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg ‖A i‖)]

lemma two_parts_lower (W : Finset Δ) (A D : Δ → ℂ) {s B C τ : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hτ : 0 < τ) (hτ' : τ ≤ 1/10000)
    (hC : 60*C*τ ≤ 1/10000)
    (hA : energy A ≤ (1+15*τ)*s)
    (hD : B * energy D ≤ 2*C+3)
    (hc : s*(𝔼 i, if i ∈ W then ‖D i‖^2 else 0) ≤ 0.81)
    (ht : (𝔼 i, if i ∈ W then (0:ℝ) else ‖A i‖^2) ≤ 6*τ^2*B) :
    -0.92 ≤ mixed A D := by
  have he := two_parts W A D hs (mul_pos hτ hB)
  have hi : (τ*B)⁻¹*(𝔼 i, if i ∈ W then (0:ℝ) else ‖A i‖^2) ≤ 6*τ := by
    rw [inv_mul_le_iff₀ (mul_pos hτ hB)]
    exact ht.trans_eq (by ring)
  have ha : s⁻¹ * energy A ≤ 1+15*τ := by rw [inv_mul_le_iff₀ hs,mul_comm s]; exact hA
  linarith only [hi,ha,hτ',hC,he,hc,mul_le_mul_of_nonneg_left hD hτ.le]

lemma pair_expand (G J P : Δ → ℂ) (s : ℝ) :
    mixed (G-J) (fun i => P i - (s:ℂ)⁻¹ * J i) =
      mixed G P - s⁻¹ * mixed G J - mixed P J + s⁻¹ * energy J := by
  simp only [mixed,energy,mul_expect,← expect_sub_distrib,← expect_add_distrib,Pi.sub_apply]
  refine expect_congr rfl fun i _ => ?_
  rw [pair_symm (P i),← Cell.diagonal_pair (J i)]
  unfold pair
  simp only [map_sub,map_mul,Complex.conj_ofReal,← Complex.ofReal_inv,sub_mul,
    mul_sub,Complex.sub_re]
  rw [mul_left_comm (G i) ((↑(s⁻¹)):ℂ),mul_left_comm (J i) ((↑(s⁻¹)):ℂ),
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

lemma contradiction_scalar (W : Finset Δ) (G J P : Δ → ℂ) {s p C τ : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hp' : p ≤ 1) (hC : 0 < C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/10000) (htiny : 60*C*τ ≤ 1/10000)
    (hG : energy (G-J) ≤ (1+15*τ)*s)
    (hP : energy P ≤ C/(p*s)) (hJ : energy J ≤ 1.01*s)
    (hGP : mixed G P ≤ 0.01) (hPJ : mixed P J = 1)
    (hGJ : (1-6*τ)*s ≤ mixed G J)
    (hc : s*(𝔼 i, if i ∈ W then ‖P i - (s:ℂ)⁻¹*J i‖^2 else 0) ≤ 0.81)
    (ht : (𝔼 i, if i ∈ W then (0:ℝ) else ‖(G-J) i‖^2) ≤ 6*τ^2*(p^2*s)) :
    False := by
  let D := fun i => P i - (s:ℂ)⁻¹*J i
  have hD : p^2*s*energy D ≤ 2*C+3 := by
    have he : energy D ≤ 2*energy P + 2*s⁻¹^2 * energy J := by
      simp only [energy,mul_expect,←expect_add_distrib]
      refine expect_le_expect fun i _ => (norm_gap_sq _ _).trans_eq ?_
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow,mul_assoc]
    have hlu : energy D ≤ 2*(C/(p*s)) + 2*s⁻¹^2 * (1.01*s) :=
      he.trans (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
        (mul_le_mul_of_nonneg_left hJ (by positivity)))
    refine (mul_le_mul_of_nonneg_left hlu (by positivity)).trans ?_
    rw [show p^2*s*(2*(C/(p*s))+2*s⁻¹^2*(1.01*s)) = 2*p*C+2.02*p^2 by field_simp; ring]
    nlinarith only [mul_le_mul_of_nonneg_right hp' hC.le,hp',hp]
  have he := two_parts_lower W (G-J) D hs (by positivity) hτ hτ' htiny hG hD hc ht
  unfold D at he
  rw [pair_expand,hPJ] at he
  have h1 : 1-6*τ ≤ s⁻¹ * mixed G J := by rw [le_inv_mul_iff₀ hs,mul_comm s]; exact hGJ
  have h2 : s⁻¹ * energy J ≤ 1.01 := by rw [inv_mul_le_iff₀ hs,mul_comm s]; exact hJ
  linarith only [he,hGP,h1,h2,hτ']

end NineCM.Extreme

end
end

section

/-! Norm and correlation estimates for a positive test measure supported on one residue slice. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Edge Fejer Supply Orders Balance

variable {M E T N R : ℕ} [NeZero N] {t η τ C ζ κ₀ : ℝ} {z : Triple}

lemma physical_small {g S : Grid N → ℂ}
    (hs : (∑ y, ‖S y‖) = 1)
    (hg : (∑ y, ‖S y‖ * ‖g y‖^2) ≤ 1/10000) :
    mixed (Cubic81.Fejer.wave g) (Cubic81.Fejer.wave S) ≤ 0.01 := by
  rw [mixed]
  simp only [pair,← Complex.re_expect,← Cubic81.Fejer.wave_inner,Complex.re_sum]
  have hh : 2*0.01 * (∑ y, pair (g y) (S y)) ≤
      ∑ y, (‖S y‖ * ‖g y‖^2 + 0.01^2 * ‖S y‖) := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h1 := (le_abs_self _).trans (pair_bound (g y) (S y))
    linarith only [h1, mul_nonneg (norm_nonneg (S y)) (sq_nonneg (‖g y‖-0.01))]
  rw [sum_add_distrib,← mul_sum,hs] at hh
  unfold pair at hh
  linarith only [hg,hh]

lemma Test.energy_bound {x : Residue.Ring M} {S : Grid N → ℂ}
    (h : Test R M T ζ τ C x S) (hs : (∑ y, ‖S y‖) = 1) :
    energy (Cubic81.Fejer.wave S) ≤ C / (rate M T * share M T) := by
  rw [energy,wave_mass]
  have hh := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_right (h.bound y) (norm_nonneg (S y))
  simpa only [← sq,← mul_sum,hs,mul_one] using hh

lemma Test.mixed_box {x : Residue.Ring M} {S : Grid N → ℂ}
    (h : Test R M T ζ τ C x S) (hN : 32*T < N) (hs : ∑ y, (S y).re = 1) :
    mixed (Cubic81.Fejer.wave S) (Edge.wave (bulk M T x)) = 1 := by
  have hsup : ∀ y, S y ≠ 0 → ∃ v ∈ bulk M T x, reduce N v = y := by
    intro y hy
    obtain ⟨v,hv,hx,he,_⟩ := (h.points y hy).1
    exact ⟨v,mem_filter.mpr ⟨hv,hx⟩,he⟩
  simp only [mixed,pair,← Complex.re_expect,bulkSignal_mixed hN hsup,Complex.re_sum,hs]

lemma log_small (hM : 0 < M) (hτ : 0 < τ) :
    ∀ᶠ T : ℕ in atTop, ((spanSize T)^20)⁻¹ ≤ τ * (rate M T)^2 := by
  have hc := constant_pos hM
  filter_upwards [spanSize_lim.eventually (eventually_ge_atTop 1),
    spanSize_lim.eventually (eventually_ge_atTop (τ*(6*constant M)^2)⁻¹),
    eventually_gt_atTop 1] with T hl he ht
  have h0 := spanSize_pos (show 2 ≤ T by omega)
  have hlog := Real.log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have hrate : rate M T * spanSize T = 6 * constant M := by rw [rate,spanSize]; field_simp
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at he
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine he.trans ?_
  rw [← hrate]
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 20))
    (show 0 ≤ τ*(rate M T)^2 by positivity)
  linarith only [hp]

lemma box_tight (hM : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ x : Residue.Ring M, ((bulk M T x).card:ℝ) ≤ 1.01 * share M T := by
  let _ : NeZero M := ⟨hM.ne'⟩
  filter_upwards [pad_relative (η:=1) zero_lt_one M (by norm_num : (0:ℝ)<0.01),
    eventually_gt_atTop 0] with T hb ht x
  have h : bulk M T x ⊆ bulk M (T+pad 1 T) x := filter_subset_filter _ (cube_subset (by omega))
  refine (Nat.cast_le.mpr (card_le_card h)).trans ((bulk_upper ht (pad_le zero_lt_one ht) x).trans ?_)
  linarith only [hb]

lemma point_tail {p k : ℝ} (hp : 0 < p) (hk : k ≤ τ*p^2) {A J P : ℂ}
    (h : ‖A‖ ≤ k * ‖P‖ / p) :
    ‖A-J‖^2 ≤ 2*(τ*p)^2 * ‖P‖^2 + 2*‖J‖^2 := by
  have h' : ‖A‖ ≤ τ*p * ‖P‖ := by
    refine h.trans ((div_le_iff₀ hp).mpr ?_)
    exact (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_eq (by ring)
  have h'' := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [mul_pow (τ*p)] at h''
  linarith only [h'',norm_gap_sq A J]

variable [NeZero E] [NeZero M] [DecidableEq (Residue.Ring M)]
    {x : Residue.Ring M} {j : Ticket E} {g : Grid N → ℂ} {W : Finset (Freq N)}

lemma Output.tail (h : Output t η ζ τ κ₀ z R M E T x j g W)
    (hN : 32*T < N) (hT : 1 < T)
    (hk : ((spanSize T)^20)⁻¹ ≤ τ*(rate M T)^2)
    (hb : ((bulk M T x).card:ℝ) ≤ 1.01 * share M T)
    (ho : (𝔼 ξ : Freq N, if ξ ∈ W then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
      τ^2 * rate M T ^ 2 * share M T) :
    (𝔼 ξ, if ξ ∈ W then (0:ℝ) else ‖(Cubic81.Fejer.wave g - Edge.wave (N:=N) (bulk M T x)) ξ‖^2) ≤
      6*τ^2*(rate M T^2*share M T) := by
  let P := Cell.part (Residue.res M) (primeBox T) x
  let J := Edge.wave (N:=N) (bulk M T x)
  have hp := rate_pos (NeZero.pos M) hT
  have he : (𝔼 ξ : Freq N, ‖Edge.wave P ξ‖^2) ≤ 2*share M T := by
    rw [Edge.parseval (B:=T) (fun _ hy => Packet.part_small hy)
      (by exact_mod_cast (show 2*T<N by omega))]
    have hsub : P ⊆ bulk M T x := by
      intro y hy
      obtain ⟨hm,hx⟩ := mem_filter.mp hy
      exact bulk_mem.mpr ⟨(primeBox_mem.mp hm).1,hx⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (hb.trans (by linarith only [share_pos (NeZero.pos M) T]))
  refine le_trans (b:=(𝔼 ξ : Freq N, (2*(τ*rate M T)^2 * ‖Edge.wave P ξ‖^2 +
    2*(if ξ ∈ W then (0:ℝ) else ‖J ξ‖^2)))) ?_ ?_
  · refine expect_le_expect fun ξ _ => ?_
    split
    · positivity
    · rename_i hξ
      exact point_tail hp hk (h.outside _ hξ)
  · rw [expect_add_distrib,←mul_expect,←mul_expect]
    unfold J
    linarith only [ho,mul_le_mul_of_nonneg_left he (sq_nonneg (τ * rate M T))]

end NineCM.Extreme

end
end

section

/-! Passing from an endpoint test to a uniform strict gain for each individual label. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Edge Fejer Supply Orders Balance

variable {M E T N R : ℕ} {t η τ C ζ κ₀ δ a : ℝ} {z : Triple}

structure Selected (t η τ κ₀ : ℝ) (z : Triple) (E T : ℕ) [NeZero E] [NeZero N]
    (j : Ticket E) (W : Finset (Freq N)) : Prop where
  volume : (𝔼 ξ : Freq N, if ξ ∈ W then (1:ℝ) else 0) ≤ (T:ℝ)^(-6+κ₀)
  coeff : ∀ ξ ∈ W, ∀ i, 1-7*τ ≤ ‖Cell.coeff (orient z i) (poolLabel (labelMap E)) (pool3 t η T) ξ (j i)‖
  adjusted : ∀ ξ ∈ W, ∀ i, 1-6*τ ≤ ‖Beam.value t η (orient z i) E T ξ (j i)‖

def Testing (t η τ κ₀ ζ C : ℝ) (z : Triple) (R M E T N : ℕ)
    [NeZero N] [NeZero E] : Prop :=
  ∀ (x : Residue.Ring M), IsUnit x → ∀ (j : Ticket E) (W : Finset (Freq N)),
    Selected t η τ κ₀ z E T j W →
    ∃ S : Grid N → ℂ, Test R M T ζ τ C x S ∧ (∑ y, ‖S y‖) = 1 ∧
      (∑ y, (S y).re) = 1 ∧
      share M T * (𝔼 ξ : Freq N, if ξ ∈ W then
        ‖Cubic81.Fejer.wave S ξ - (share M T:ℂ)⁻¹ * Edge.wave (bulk M T x) ξ‖^2 else 0) ≤ 0.81

def Sampling (t : ℝ) (z : Triple) : Prop :=
  ∃ C τ κ₀ β : ℝ, 0 < C ∧ 0 < τ ∧ τ ≤ 1/10000 ∧ 60*C*τ ≤ 1/10000 ∧ 15*τ < κ₀ ∧
    0 < β ∧ ∀ η : ℝ, regular η → η ≤ τ/100 → ∀ ζ ∈ Set.Ioo (0:ℝ) 4, ∀ᶠ R : ℕ in atTop,
    Sieve.orderLoss R ζ β → ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
       [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
      ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → T.factorial ∣ N →
        Testing t η τ κ₀ ζ C z R (mainModulus R) (exponent R) T N

set_option maxHeartbeats 2800000 in
theorem at_fixed_modulus [NeZero E] [NeZero M] [DecidableEq (Residue.Ring M)]
    (r : Root t) (hη : regular η) (hC : 0 < C) (hτ : 0 < τ) (hτ' : τ ≤ 1/10000)
    (htiny : 60*C*τ ≤ 1/10000) (he : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus M) (y ^ E) = 1)
    (ha : ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → M ∣ N →
      AtSize t η δ a τ κ₀ ζ z R M E T N)
    (hb : ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → T.factorial ∣ N →
      Testing t η τ κ₀ ζ C z R M E T N) :
    Upper t η δ a z M E := by
  have hm := NeZero.pos M
  filter_upwards [ha,hb, joint_top r hη z hτ (by linarith only [hτ']) he hM,
    box_tight hm,log_small hm hτ,(rate_zero M).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 1,eventually_ge_atTop M] with T hA hB ho hbox hk hp' hT hMT N hn hN hmul
  have hG := hA N hN ((Nat.dvd_factorial hm hMT).trans hmul)
  intro j x hx
  by_contra! h
  obtain ⟨g,W,hg⟩ := hG j x hx h.le
  obtain ⟨S,hs,hnorm,hmass,hdis⟩ := hB N hN hmul x hx j W ⟨hg.volume,hg.coeff,hg.adjusted⟩
  have hgap : energy (Cubic81.Fejer.wave g - Edge.wave (N:=N) (bulk M T x)) ≤ (1+15*τ)*share M T :=
    hg.gap
  have hmix : (1-6*τ)*share M T ≤ mixed (Cubic81.Fejer.wave g) (Edge.wave (bulk M T x)) := by
    simpa only [mixed,pair,Complex.re_expect] using hg.mix
  exact contradiction_scalar W (Cubic81.Fejer.wave g) (Edge.wave (bulk M T x)) (Cubic81.Fejer.wave S)
    (share_pos hm T) (rate_pos hm hT) hp'.le hC hτ hτ' htiny hgap (hs.energy_bound hnorm)
    ((bulkSignal_mass hN x).trans_le (hbox x))
    (physical_small hnorm ((hg.test hC hs).trans htiny)) (hs.mixed_box hN hmass) hmix hdis
    (hg.tail hN hT hk (hbox x) (ho N hN x j W hg.include_top))

theorem upper_of_sampling (r : Root t) (h : Result t z) (hs : Sampling t z) :
    UpperResult t z := by
  obtain ⟨C,τ,κ₀,β,hC,hτ,hτ',hsmall,hκ,hβ,hS⟩ := hs
  let a := min (1/1000:ℝ) (min τ (1/100000000*τ^6/100))
  have ha : 0 < a := by unfold a; positivity
  have he : 100*a ≤ 1/100000000*τ^6 := by
    linarith only [show a ≤ 1/100000000*τ^6/100 from
      (min_le_right _ _).trans (min_le_right _ _)]
  refine ⟨a,ha,min_le_left _ _,?_⟩
  intro η hη hη' δ hd hd'
  have hητ : η ≤ τ/100 := by
    linarith only [hη',hτ,show a ≤ τ from (min_le_right _ _).trans (min_le_left _ _)]
  obtain ⟨ζ,hζ,hR⟩ := h ha hτ hτ' hβ hκ he hη hη' hd hd'
  filter_upwards [hR,hS η hη hητ ζ hζ] with R hA hB
  obtain ⟨ho,hA⟩ := hA
  intro _ _ _ _
  exact at_fixed_modulus r hη hC hτ hτ' hsmall (exponent_even R) (powers R) hA (hB ho)

end NineCM.Extreme

end
end
