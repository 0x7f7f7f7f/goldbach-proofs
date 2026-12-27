import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.EndpointLoss
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BoxAnchor
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SpectralLink
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.LocalDensity
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.LiftEstimate
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SparseOuter
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SupplyLaw
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.TestProbability
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProductGrid
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProductLattice

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! The high energy estimate cannot be saturated if the test measure has a small discrepancy on the selected frequencies. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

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
  simp only [Balance.mixed,energy,mul_expect,← expect_sub_distrib,← expect_add_distrib,Pi.sub_apply]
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

end Quartic7.Extreme

end
end

section

/-! Norm and correlation estimates for a positive test measure supported on one residue slice. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

open Edge Fejer Supply Orders Balance

variable {M : Level} {E T N R : ℕ} [NeZero N] {t η τ C ζ κ₀ : ℝ} {z : Quad}

lemma physical_small {g S : Grid N → ℂ}
    (hs : (∑ y, ‖S y‖) = 1)
    (hg : (∑ y, ‖S y‖ * ‖g y‖^2) ≤ 1/10000) :
    mixed (Fejer.wave g) (Fejer.wave S) ≤ 0.01 := by
  rw [Balance.mixed]
  simp only [pair,← Complex.re_expect,← Fejer.wave_inner,Complex.re_sum]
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
    energy (Fejer.wave S) ≤ C / (rate M T * share M T) := by
  rw [energy,wave_mass]
  have hh := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_right (h.bound y) (norm_nonneg (S y))
  simpa only [← sq,← mul_sum,hs,mul_one] using hh

lemma Test.mixed_box {x : Residue.Ring M} {S : Grid N → ℂ}
    (h : Test R M T ζ τ C x S) (hN : 32*T < N) (hs : ∑ y, (S y).re = 1) :
    mixed (Fejer.wave S) (Edge.wave (bulk M T x)) = 1 := by
  have hsup : ∀ y, S y ≠ 0 → ∃ v ∈ bulk M T x, reduce N v = y := by
    intro y hy
    obtain ⟨v,hv,hx,he,_⟩ := (h.points y hy).1
    exact ⟨v,mem_filter.mpr ⟨hv,hx⟩,he⟩
  simp only [Balance.mixed,pair,← Complex.re_expect,bulkSignal_mixed hN hsup,Complex.re_sum,hs]

lemma log_small (hM : 0 < M) (hτ : 0 < τ) :
    ∀ᶠ T : ℕ in atTop, ((logSize T)^20)⁻¹ ≤ τ * (rate M T)^2 := by
  have hc := constant_pos hM
  filter_upwards [logSize_lim.eventually (eventually_ge_atTop 1),
    logSize_lim.eventually (eventually_ge_atTop (τ*(4*constant M)^2)⁻¹),
    eventually_gt_atTop 1] with T hl he ht
  have h0 := logSize_pos (show 2 ≤ T by omega)
  have hlog := Real.log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have hrate : rate M T * logSize T = 4 * constant M := by rw [rate,logSize]; field_simp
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
    {x : Residue.Ring M} {j : Orders.Label E} {g : Grid N → ℂ} {W : Finset (Freq N)}

lemma Output.tail (h : Output t η ζ τ κ₀ z R M E T x j g W)
    (hN : 32*T < N) (hT : 1 < T)
    (hk : ((logSize T)^20)⁻¹ ≤ τ*(rate M T)^2)
    (hb : ((bulk M T x).card:ℝ) ≤ 1.01 * share M T)
    (ho : (𝔼 ξ : Freq N, if ξ ∈ W then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
      τ^2 * rate M T ^ 2 * share M T) :
    (𝔼 ξ, if ξ ∈ W then (0:ℝ) else ‖(Fejer.wave g - Edge.wave (N:=N) (bulk M T x)) ξ‖^2) ≤
      6*τ^2*(rate M T^2*share M T) := by
  let P := Cell.part (Residue.res M) (primeBox T) x
  let J := Edge.wave (N:=N) (bulk M T x)
  have hp := rate_pos (Supply.level_pos M) hT
  have he : (𝔼 ξ : Freq N, ‖Edge.wave P ξ‖^2) ≤ 2*share M T := by
    rw [Edge.parseval (B:=T) (fun _ hy => Packet.part_small hy)
      (by exact_mod_cast (show 2*T<N by omega))]
    have hsub : P ⊆ bulk M T x := by
      intro y hy
      obtain ⟨hm,hx⟩ := mem_filter.mp hy
      exact bulk_mem.mpr ⟨(primeBox_mem.mp hm).1,hx⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (hb.trans (by linarith only [share_pos (Supply.level_pos M) T]))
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

end Quartic7.Extreme

end
end

section

/-! Passing from an endpoint test to a uniform strict gain for each individual label. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

open Edge Fejer Supply Orders Balance

variable {M : Level} {E T N R : ℕ} {t η τ C ζ κ₀ δ a : ℝ} {z : Quad}

structure Selected (t η τ κ₀ : ℝ) (z : Quad) (E T : ℕ) [NeZero E] [NeZero N]
    (j : Orders.Label E) (W : Finset (Freq N)) : Prop where
  volume : (𝔼 ξ : Freq N, if ξ ∈ W then (1:ℝ) else 0) ≤ (T:ℝ)^(-4+κ₀)
  coeff : ∀ ξ ∈ W, 1-3*τ ≤ ‖Cell.coeff z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖
  adjusted : ∀ ξ ∈ W, 1-2*τ ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖

def Testing (t η τ κ₀ ζ C : ℝ) (z : Quad) (R : ℕ) (M : Level) (E T N : ℕ)
    [NeZero N] [NeZero E] : Prop :=
  ∀ (x : Residue.Ring M), IsUnit x → ∀ (j : Orders.Label E) (W : Finset (Freq N)),
    Selected t η τ κ₀ z E T j W →
    ∃ S : Grid N → ℂ, Test R M T ζ τ C x S ∧ (∑ y, ‖S y‖) = 1 ∧
      (∑ y, (S y).re) = 1 ∧
      share M T * (𝔼 ξ : Freq N, if ξ ∈ W then
        ‖Fejer.wave S ξ - (share M T:ℂ)⁻¹ * Edge.wave (bulk M T x) ξ‖^2 else 0) ≤ 0.81

def Sampling (t : ℝ) (z : Quad) : Prop :=
  ∃ C τ κ₀ β : ℝ, 0 < C ∧ 0 < τ ∧ τ ≤ 1/10000 ∧ 60*C*τ ≤ 1/10000 ∧ 15*τ < κ₀ ∧
    0 < β ∧ ∀ η : ℝ, Fejer.regular η → η ≤ τ/100 → ∀ ζ ∈ Set.Ioo (0:ℝ) 4, ∀ᶠ R : ℕ in atTop,
    Sieve.orderLoss R ζ β → ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
       [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
      ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → T.factorial ∣ N →
        Testing t η τ κ₀ ζ C z R (mainModulus R) (exponent R) T N

set_option maxHeartbeats 600000 in
theorem at_fixed_modulus [NeZero E] [NeZero M] [DecidableEq (Residue.Ring M)]
    (r : Root t) (hη : Fejer.regular η) (hC : 0 < C) (hτ : 0 < τ) (hτ' : τ ≤ 1/10000)
    (htiny : 60*C*τ ≤ 1/10000) (he : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus M) (y ^ E) = 1)
    (ha : ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → Supply.level N ≤ M →
      AtSize t η δ a τ κ₀ ζ z R M E T N)
    (hb : ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → T.factorial ∣ N →
      Testing t η τ κ₀ ζ C z R M E T N) :
    Upper t η δ a z M E := by
  have hm := Supply.level_pos M
  filter_upwards [ha,hb, outside_top r hη z hτ (by linarith only [hτ']) he hM,
    box_tight hm,log_small hm hτ,(rate_zero M).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 1,eventually_ge_atTop (idx M)] with T hA hB ho hbox hk hp' hT hMT N hn hN hmul
  obtain ⟨hR,hG⟩ := hA N hN (Residue.scalar_le ((Nat.dvd_factorial (idx_pos hm) hMT).trans hmul))
  refine ⟨hR,?_⟩
  intro j x hx
  by_contra! h
  obtain ⟨g,W,hg⟩ := hG j x hx (le_trans (le_of_eq (by ring)) h.le)
  obtain ⟨S,hs,hnorm,hmass,hdis⟩ := hB N hN hmul x hx j W ⟨hg.volume,hg.coeff,hg.adjusted⟩
  have hgap : energy (Fejer.wave g - Edge.wave (N:=N) (bulk M T x)) ≤ (1+15*τ)*share M T :=
    hg.gap
  have hmix : (1-6*τ)*share M T ≤ mixed (Fejer.wave g) (Edge.wave (bulk M T x)) := by
    simpa only [Balance.mixed,pair,Complex.re_expect] using hg.mix
  exact contradiction_scalar W (Fejer.wave g) (Edge.wave (bulk M T x)) (Fejer.wave S)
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
  obtain ⟨R,⟨ho,hA⟩,hB⟩ := (hR.and (hS η hη hητ ζ hζ)).exists
  refine ⟨R,?_⟩
  intro _ _ _ _
  exact at_fixed_modulus r hη hC hτ hτ' hsmall (exponent_even R) (powers R) hA (hB ho)

end Quartic7.Extreme

end
end

section

/-! Removing the satellite weight on a set where a single coefficient is almost maximal. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

open Edge Fejer Supply Orders

variable {M D : Level} {E T N R : ℕ} {t η τ κ₀ ζ : ℝ} {z : Quad}

lemma Selected.restrict [NeZero N] [NeZero E] {j : Orders.Label E} {W : Finset (Freq N)}
    (sel : Selected t η τ κ₀ z E T j W) (hz : z ≠ 0) (ht : τ ≤ 1/10000)
    (f : Freq N → ℂ) (s : ℝ) (hs : 0 ≤ s)
    (he : s * (𝔼 ξ : Freq N, ‖𝔼 v ∈ satellites t η T E j z, ξ (Edge.reduce N v)‖^2 *
        ‖f ξ‖^2) ≤ 0.72) :
    s * (𝔼 ξ : Freq N, if ξ ∈ W then ‖f ξ‖^2 else 0) ≤ 0.74 := by
  have hh : s * (0.99 * (𝔼 ξ : Freq N, if ξ ∈ W then ‖f ξ‖^2 else 0)) ≤ 0.72 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs) he
    rw [mul_expect]
    refine expect_le_expect fun ξ _ => ?_
    by_cases h : ξ ∈ W
    · rw [ite_eq_left h,← Packet.coeff_satellites t η T E j hz]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hl : (0.999:ℝ) ≤ ‖Cell.coeff z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ :=
        by linarith only [sel.coeff ξ h,ht]
      exact le_trans (by norm_num : (0.99:ℝ) ≤ 0.999^2) (pow_le_pow_left₀ (by norm_num) hl 2)
    · rw [ite_eq_right h,mul_zero]
      positivity
  linarith only [hh]

def RowBound (t η τ κ₀ : ℝ) (z : Quad) (E T : ℕ) [NeZero E]
    (h : M ∣ D) [Fintype (Residue.Ring D)] : Prop :=
  ∀ {N : ℕ} [NeZero N], 32*T < N → ∀ x : Residue.Ring M, IsUnit x →
    ∀ (j : Orders.Label E) (W : Finset (Freq N)), Selected t η τ κ₀ z E T j W →
    ∀ S : Grid N → ℂ, Semi.Profile T h x S →
      share M T * (𝔼 ξ : Freq N, if ξ ∈ W then
        ‖Fejer.wave S ξ - (share M T:ℂ)⁻¹ * Edge.wave (bulk M T x) ξ‖^2 else 0) ≤ 0.74

set_option maxHeartbeats 650000 in
theorem row_late (r : Root t) (hη : Fejer.regular η) (hz : z ≠ 0)
    (ht : τ ≤ 1/10000) (κ₀ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
    ∀ [NeZero (exponent R)] (D : Level) [Fintype (Residue.Ring D)], 0 < D →
    ∀ h : mainModulus R ∣ D, ∀ᶠ T : ℕ in atTop,
        RowBound t η τ κ₀ z (exponent R) T h := by
  obtain ⟨K,hK,hf⟩ := Packet.fibre_late r hη hz
  filter_upwards [hf,Semi.profile_row (K:=K) (by linarith) hζ] with R hf hr
  intro ho _ D _ hd h
  filter_upwards [hf,hr ho D hd h (K*exponent R) η hη.1,
    Packet.local_late r hη hz R, r.satellites_short hη z, pad_double hη] with T hf hr hl hs hp
  intro N _ hN x hx j W sel S hS
  have hl' := hl j
  have he : (T:ℝ)^(1-2*η) ≤ (pad η T:ℝ) := Nat.le_ceil _
  apply sel.restrict hz ht _ _ (share_pos (mainModulus_pos R) T).le
  refine hr hN x _ S hx hl'.nonempty ?_ hl'.common (hf ζ j) hS
  intro v hv w hw
  exact (norm_sub_le v w).trans (by linarith only [hs _ j v hv,hs _ j w hw,hp,he])

end Quartic7.Extreme

end
end

section

/-! Combining a fixed-denominator approximation with separate bounds off the arcs. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

open Edge Supply

lemma close_on_arcs (z y w : ℂ) :
    ‖z-w‖^2 ≤ 1.05*‖y-w‖^2 + 21*‖y-z‖^2 := by
  have ht : ‖z-w‖ ≤ ‖y-z‖ + ‖y-w‖ := by
    rw [norm_sub_rev y z]
    exact norm_sub_le_norm_sub_add_norm_sub z y w
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg (20*‖y-z‖ - ‖y-w‖)]

lemma share_volume {T : ℕ} {M : Level} (hm : 0 < M) (ht : 1 ≤ T) :
    share M T ≤ 81 * (T:ℝ)^4 := by
  have h : (1:ℝ) ≤ idx M := by exact_mod_cast idx_pos hm
  have h' : (1:ℝ) ≤ T := by exact_mod_cast ht
  unfold share Supply.volume
  refine le_trans (div_le_self (by positivity) h) ?_
  calc
    _ ≤ (3*(T:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

variable {M : Level} {T N Q : ℕ} [NeZero N] {b : ℝ}

set_option maxHeartbeats 520000 in
lemma combine_arcs (s : ℝ) (hs : 0 < s) (hsize : s ≤ 81 * (T:ℝ)^4)
    (W : Finset (Freq N)) (F G J : Freq N → ℂ)
    (hrow : s * (𝔼 ξ : Freq N, if ξ ∈ W then ‖G ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) ≤ 0.74)
    (hnear : s * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
        ‖G ξ-F ξ‖^2 else 0) ≤ 0.0001)
    (hfar : Sparse.energy T (Sparse.tail W T b Q) F ≤ 0.0001)
    (hbox : (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then (0:ℝ) else ‖J ξ‖^2) ≤
        0.0001*s) :
    s * (𝔼 ξ : Freq N, if ξ ∈ W then ‖F ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) ≤ 0.81 := by
  have hfar' : s * (𝔼 ξ : Freq N, if ξ ∈ Sparse.tail W T b Q then ‖F ξ‖^2 else 0) ≤
      81*0.0001 := by
    refine le_trans (mul_le_mul_of_nonneg_right hsize (expect_nonneg ?_)) ?_
    · intro ξ _
      split <;> positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hfar (by norm_num)
  have hb : s*(s⁻¹^2 * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then (0:ℝ) else ‖J ξ‖^2)) ≤
      0.0001 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbox (sq_nonneg _)) hs.le) ?_
    exact le_of_eq (by field_simp)
  have h : (𝔼 ξ : Freq N, if ξ ∈ W then ‖F ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) ≤
      1.05 * (𝔼 ξ : Freq N, if ξ ∈ W then ‖G ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) +
      21 * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖G ξ-F ξ‖^2 else 0) +
      2 * (𝔼 ξ : Freq N, if ξ ∈ Sparse.tail W T b Q then ‖F ξ‖^2 else 0) +
      2 * (s⁻¹^2 * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then (0:ℝ) else ‖J ξ‖^2)) := by
    simp only [mul_expect,← expect_add_distrib]
    refine expect_le_expect fun ξ _ => ?_
    simp only [Sparse.tail,mem_filter]
    by_cases hw : ξ ∈ W
    · by_cases ha : Sparse.major T b Q ξ
      · simpa only [hw,ha,ite_true,not_true_eq_false,and_false,ite_false,mul_zero,add_zero]
          using close_on_arcs (F ξ) (G ξ) ((s:ℂ)⁻¹*J ξ)
      · have hq := norm_gap_sq (F ξ) ((s:ℂ)⁻¹*J ξ)
        rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow] at hq
        simp only [hw,ha,ite_true,not_false_eq_true,and_self,ite_false,mul_zero,add_zero]
        linarith only [hq,sq_nonneg ‖G ξ-(s:ℂ)⁻¹*J ξ‖]
    · simp only [hw,false_and,ite_false,mul_zero,zero_add,add_zero]
      split <;> positivity
  linarith only [mul_le_mul_of_nonneg_left h hs.le,hrow,hnear,hfar',hb]

lemma measure_tail (W : Finset (Freq N)) (A B : Finset Quad)
    (h : Sparse.energy T (Sparse.tail W T b Q) (Sparse.signal A B) ≤ 0.0001) :
    Sparse.energy T (Sparse.tail W T b Q) (Fejer.wave (Semi.measure N A B)) ≤ 0.0001 := by
  have hf : Fejer.wave (Semi.measure N A B) = Sparse.signal A B := funext (Semi.wave_measure A B)
  rw [hf]
  exact h

end Quartic7.Extreme

end
end

section

/-! Averaging the individual product laws after estimating each pair against the same box. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

open Edge Supply Orders Fejer

variable {M D : Level} {E T N R Q : ℕ} {t d η τ b ζ C K : ℝ} {Ω : Set Semi.Space} {z : Quad}

def Approx (t d : ℝ) (Ω : Set Semi.Space) (T N Q : ℕ) [NeZero N]
    (b : ℝ) (h : M ∣ D) [Fintype (Residue.Ring D)] : Prop :=
  ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B → A*B = T →
    ∀ x y : Residue.Ring M, IsUnit x → IsUnit y →
    ∃ S : Grid N → ℂ, Semi.Profile T h (x*y) S ∧
      share M T * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
      ‖Fejer.wave S ξ - Fejer.wave (Semi.measure N (Semi.primes t (Semi.cube d) A M x)
        (Semi.primes t Ω B M y)) ξ‖^2 else 0) ≤ 0.0001

def ApproxLate (t d : ℝ) (Ω : Set Semi.Space) (b : ℝ) : Prop :=
  ∀ {M D : Level} {Q : ℕ} [Fintype (Residue.Ring M)] [Fintype (Residue.Ring D)],
    0 < D → ∀ h : M ∣ D, D ≤ Supply.level Q.factorial → ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      32*T < N → T.factorial ∣ N → Approx t d Ω T N Q b h

set_option maxHeartbeats 800000 in
theorem testing_of_mixture [NeZero M] [NeZero E] [NeZero N]
    [Fintype (Residue.Ring M)] [Fintype (Residue.Ring D)]
    {h : M ∣ D} (ht : 1 ≤ T) (hN : 32*T < N)
    (hrow : RowBound t η τ (b/100) z E T h)
    (hnear : Approx t d Ω T N Q b h)
    (hfar : ∀ (j : Orders.Label E) (W : Finset (Freq N)),
        Sparse.volume W ≤ (T:ℝ)^(-4+b/100) → Sparse.Saturated (T:=T) t η τ z j W →
        ∀ A B : Finset Quad, Sparse.Pair t K T A B →
          Sparse.energy T (Sparse.tail W T b Q) (Sparse.signal A B) ≤ 0.0001)
    (hbox : ∀ x : Residue.Ring M, (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
        (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤ 0.0001*share M T)
    (hout : ∀ x : Residue.Ring M, IsUnit x → Semi.Output t d Ω R T ζ τ C K x N) :
    Testing t η τ (b/100) ζ C z R M E T N := by
  intro x hx j W sel
  have g := hout x hx
  have hs := share_pos (Supply.level_pos M) T
  refine ⟨_,g.test,g.norm,g.re,?_⟩
  rw [mul_comm,← le_div_iff₀ hs]
  apply Semi.wave_sample_bound g.nonempty (Semi.left t d) (Semi.right t Ω T x) W
    (fun ξ => (share M T:ℂ)⁻¹ * Edge.wave (bulk M T x) ξ)
  intro i hi
  obtain ⟨A,B,hA,hB,hAB,u,v,hu,hv,hm,ha,hb⟩ := g.rep i hi
  obtain ⟨S,hS,he⟩ := hnear A B hA hB hAB u v hu hv
  rw [hm] at hS
  rw [← ha,← hb] at he
  rw [le_div_iff₀ hs,mul_comm]
  exact combine_arcs _ hs (share_volume (Supply.level_pos M) ht) W _ _ _
    (hrow hN x hx j W sel S hS) he
    (measure_tail W _ _ (hfar j W sel.volume sel.adjusted _ _ (g.pair i hi))) (hbox x)

end Quartic7.Extreme

end
end

section

/-! Choosing a single loss before the order modulus and the fixed-denominator threshold. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Extreme

open Edge Supply Orders Fejer

variable {t d C b : ℝ} {Ω : Set Semi.Space} {z : Quad}

set_option maxHeartbeats 800000 in
theorem sampling_of_bounds (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t)
    (hb : 0 < b) (hb' : b ≤ 1/10^6) (hC : 0 < C)
    (hout : Semi.SupplyResult t d Ω C) (hnear : ApproxLate t d Ω b) :
    Sampling t z := by
  obtain ⟨τ₀,hτ₀,hfar⟩ := hs
  let τ := min τ₀ (min (b/3000) (1/(1000000*C)))
  have hτ : 0 < τ := by unfold τ; positivity
  have hsmall : τ ≤ b/3000 := (min_le_right _ _).trans (min_le_left _ _)
  have ht : τ ≤ 1/10000 := by linarith only [hsmall,hb']
  have hprice : τ * (1000000*C) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 1000000*C)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C,τ,b/100,0.0001,hC,hτ,ht,by linarith only [hprice],by linarith only [hsmall,hb],
    by norm_num,?_⟩
  intro η hη he ζ hζ
  filter_upwards [hout τ ⟨hτ,ht⟩ ζ hζ,row_late r hη hz ht (b/100) hζ.1] with R ho hr
  intro hl hm hex hf hd
  obtain ⟨K,hK,hg⟩ := ho hl
  obtain ⟨Q₀,hq⟩ := hfar (m:=exponent R) (δ:=0.0001) hb hb' hτ (min_le_left _ _)
    hη he hK (by norm_num) hz
  let Q := max Q₀ (idx (mainModulus R))
  let D := mainModulus R * Supply.level Q.factorial
  have hD : 0 < D := bot_lt_iff_ne_bot.mpr
    (mul_ne_zero (mainModulus_pos R).ne' (scalar_pos (Nat.factorial_pos Q)).ne')
  have h : mainModulus R ∣ D := dvd_mul_right _ _
  have hQ : D ≤ Supply.level Q.factorial := Ideal.dvd_iff_le.mp (dvd_mul_left _ _)
  let _ : NeZero D := ⟨hD.ne'⟩
  let _ : Finite (Residue.Ring D) := Residue.finite _
  let _ : Fintype (Residue.Ring D) := Fintype.ofFinite _
  filter_upwards [hg,hr hl D hD h,hnear hD h hQ,hq Q (le_max_left _ _),
    Sparse.box_tail (mainModulus R) hb (δ:=0.0001) (by norm_num) Q (le_max_right _ _),
    eventually_ge_atTop 1] with T hg hr hn hq hbox ht N _ hN hmul
  exact testing_of_mixture ht hN hr (hn N hN hmul) (hq N hN hmul) (hbox N hN hmul)
    (hg N hN hmul)

theorem sampling_of_layout (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t)
    (hout : ∀ {d : ℝ} {Ω : Set Semi.Space}, Semi.GoodWindow t d Ω →
      ∃ C : ℝ, 0 < C ∧ Semi.SupplyResult t d Ω C)
    (hnear : ∀ {a : ℝ} {V : Finset Semi.Space}, LogGrid.Layout t a V →
      ApproxLate t (Real.exp a-1) (LogGrid.patch V (1000*a)) 0.0000001) :
    Sampling t z := by
  obtain ⟨a,V,hl⟩ := LogGrid.exists_layout r.quart
  obtain ⟨C,hC,hout'⟩ := hout hl.window
  exact sampling_of_bounds r hz hs (by norm_num) (by norm_num) hC hout' (hnear hl)

end Quartic7.Extreme

end
end
