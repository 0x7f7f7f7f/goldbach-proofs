import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FourierTools
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.PrimeReplacement
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MarkTheory
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Counting the boundary of a box in a fixed arithmetic class. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Supply

open Fejer Edge Residue Cell Orders Overlap Balance

variable {η t τ : ℝ} {M : Level} {E N T : ℕ}

lemma pad_double (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, 2*(pad η T : ℝ) ≤ (T:ℝ)^(1-η) := by
  have he := ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 4)
  filter_upwards [he,eventually_gt_atTop 1] with T h ht
  change 4 ≤ (T:ℝ)^η at h
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have he' := Real.one_le_rpow ht' (show 0 ≤ 1-2*η by linarith only [hη.1,hη.2])
  have hu : (pad η T:ℝ) < (T:ℝ)^(1-2*η)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [show (1:ℝ)-η = η+(1-2*η) by ring,Real.rpow_add (by positivity : 0 < (T:ℝ))]
  linarith only [he',hu,mul_le_mul_of_nonneg_right h (show 0 ≤ (T:ℝ)^(1-2*η) by positivity)]

lemma bulk_core {D : ℕ} (hd : D ≤ T) {x : Residue.Ring M}
    {y : Quad} (hy : y ∈ bulk M (T-D) x) {d : Quad}
    (hb : ‖d‖ ≤ D) (hr : res M d = 0) : y+d ∈ bulk M T x := by
  obtain ⟨h,hx⟩ := bulk_mem.mp hy
  rw [Nat.cast_sub hd] at h
  exact bulk_mem.mpr ⟨(norm_add_le _ _).trans (by linarith only [h,hb]),by rw [map_add,hr,add_zero,hx]⟩

lemma bulk_shell_bound (hT : 0 < T) {D : ℕ} (hd : D ≤ T) (x : Residue.Ring M) :
    ((bulk M T x).card:ℝ) - (bulk M (T-D) x).card ≤ padCost M T D := by
  have h : bulk M T x ⊆ bulk M (T+D) x := filter_subset_filter _ (cube_subset (by omega))
  unfold padCost
  linarith only [bulk_dif hT hd x,
      (Nat.cast_le (α:=ℝ)).mpr (card_le_card h),show (0:ℝ) ≤ (T:ℝ)^3*idx M by positivity]

end Quartic5.Supply

end
end

section

/-! Averaging over differences of two shifts. Restricting to a smaller cube gives a lower bound for the retained mass of a residue slice. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Supply

open Edge

variable {N : ℕ} {M : Level} {T : ℕ} [NeZero N]

/-- Characteristic function of one residue slice of the cube on the periodic grid. -/
def bulkSignal (N : ℕ) (M : Level) (T : ℕ) [NeZero N] (x : Residue.Ring M) (y : Grid N) : ℂ :=
  if y ∈ (bulk M T x).image (reduce N) then 1 else 0

theorem bulkSignal_wave (hN : 32*T < N) (x : Residue.Ring M) (ξ : Freq N) :
    Fejer.wave (bulkSignal N M T x) ξ = Edge.wave (bulk M T x) ξ := by
  have hi : Set.InjOn (reduce N) ↑(bulk M T x) :=
    Overlap.small_grid (B:=T) (fun _ hy => (bulk_mem.mp hy).1)
      (by exact_mod_cast (show 2*T<N by omega))
  simp only [Fejer.wave,bulkSignal,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_image hi]
  rfl

lemma bulkSignal_mass (hN : 32*T < N) (x : Residue.Ring M) :
    (𝔼 ξ : Freq N, ‖Edge.wave (bulk M T x) ξ‖^2) = ((bulk M T x).card:ℝ) :=
  Edge.parseval (B:=T) (fun _ hy => (bulk_mem.mp hy).1)
    (by exact_mod_cast (show 2*T<N by omega))

lemma bulkSignal_mixed (hN : 32*T<N) {x : Residue.Ring M} {S : Grid N → ℂ}
    (hs : ∀ y, S y ≠ 0 → ∃ v ∈ bulk M T x, reduce N v = y) :
    (𝔼 ξ, Fejer.wave S ξ * conj (Edge.wave (bulk M T x) ξ)) = ∑ y, S y := by
  simp_rw [← bulkSignal_wave hN]
  rw [← Fejer.wave_inner]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : S y = 0
  · rw [h,zero_mul]
  · have hm := mem_image.mpr (hs y h)
    simp [bulkSignal,hm]

lemma wave_mass (S : Grid N → ℂ) :
    (𝔼 ξ, ‖Fejer.wave S ξ‖^2) = ∑ y, ‖S y‖^2 := by
  have he := congrArg Complex.re (Fejer.wave_inner S S).symm
  simpa only [Complex.re_expect,Complex.re_sum,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq] using he

def averaging (V : Finset Quad) (ξ : Freq N) := ‖𝔼 v ∈ V, ξ (reduce N v)‖^2

lemma averaging_le {V : Finset Quad} (hv : V.Nonempty) (ξ : Freq N) :
    averaging V ξ ≤ 1 := by
  have h : ‖𝔼 v ∈ V, ξ (reduce N v)‖ ≤ 1 :=
    (Rect.avg_triangle V _).trans (expect_le hv fun _ _ => (AddChar.norm_apply _ _).le)
  exact (sq_le_one_iff_abs_le_one _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])

lemma averaging_mix (V : Finset Quad) (F G : Grid N → ℂ) :
    (𝔼 ξ, averaging V ξ * Balance.pair (Fejer.wave F ξ) (Fejer.wave G ξ)) =
      𝔼 v ∈ V, 𝔼 w ∈ V, ∑ y, Balance.pair (F (y + reduce N (v - w))) (G y) := by
  have h := Fejer.wave_inner (Fejer.synth (Packet.pairValue V * Fejer.wave F)) G
  simp only [Fejer.wave_synth,Pi.mul_apply] at h
  rw [Packet.synth_pair] at h
  rw [show (𝔼 ξ, averaging V ξ * Balance.pair (Fejer.wave F ξ) (Fejer.wave G ξ)) =
      (𝔼 ξ, Packet.pairValue V ξ * Fejer.wave F ξ * conj (Fejer.wave G ξ)).re by
        simp only [Complex.re_expect,Packet.pairValue,mul_assoc,Complex.re_ofReal_mul,
          Balance.pair,averaging]]
  rw [← h, Complex.re_sum]
  simp only [Packet.doubleSlide,Packet.slide,expect_mul,Complex.re_expect,
    Balance.pair,map_sub,← add_sub_assoc]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [← expect_sum_comm]

lemma averaging_mass_le (V : Finset Quad) (S : Grid N → ℂ) :
    (𝔼 ξ, averaging V ξ * ‖Fejer.wave S ξ‖^2) ≤
      𝔼 v ∈ V, 𝔼 w ∈ V, ∑ y, ‖S y‖ * ‖S (y+reduce N (v-w))‖ := by
  simp_rw [← Cell.diagonal_pair]
  rw [averaging_mix]
  refine expect_le_expect fun _ _ => expect_le_expect fun _ _ => sum_le_sum fun _ _ => ?_
  rw [mul_comm]
  exact (le_abs_self _).trans (Balance.pair_bound _ _)

lemma averaging_core {V : Finset Quad} (hV : V.Nonempty)
    (hN : 32*T < N) (x : Residue.Ring M) {D : ℕ} (hd : D ≤ T)
    (hr : ∀ v ∈ V, ∀ w ∈ V, ‖v-w‖ ≤ (D:ℝ))
    (hc : ∀ v ∈ V, ∀ w ∈ V, Residue.res M v = Residue.res M w) :
    ((bulk M (T-D) x).card:ℝ) ≤
      𝔼 ξ : Freq N, averaging V ξ * ‖Edge.wave (bulk M T x) ξ‖^2 := by
  simp_rw [← bulkSignal_wave hN,← Cell.diagonal_pair]
  rw [averaging_mix]
  refine le_expect hV fun v hv => le_expect hV fun w hw => ?_
  let J := bulkSignal N M T x
  let P := bulk M (T-D) x
  have hsub : P ⊆ bulk M T x := filter_subset_filter _ (cube_subset (Nat.sub_le _ _))
  have hinj : Set.InjOn (reduce N) ↑P :=
    Overlap.small_grid (B:=T) (fun _ hy => (bulk_mem.mp (hsub hy)).1)
      (by exact_mod_cast (show 2*T<N by omega))
  have hnn (y : Grid N) : 0 ≤ Balance.pair (J (y+reduce N (v-w))) (J y) := by
    simp only [Balance.pair,J,bulkSignal]
    split <;> split <;> simp
  have he : ((bulk M (T-D) x).card:ℝ) = ∑ _ ∈ P.image (reduce N), (1:ℝ) := by
    simp [card_image_of_injOn hinj,P]
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=P.image (reduce N))
    (subset_univ _) (fun y _ _ => hnn y))
  refine sum_le_sum fun y hy => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  have h1 : reduce N u ∈ (bulk M T x).image (reduce N) := mem_image_of_mem _ (hsub hu)
  have h2 : reduce N u + reduce N (v-w) ∈ (bulk M T x).image (reduce N) := by
    rw [← map_add]
    exact mem_image_of_mem _ (bulk_core hd hu (hr _ hv _ hw) (by rw [map_sub,hc _ hv _ hw,sub_self]))
  simp only [bulkSignal, Balance.pair, ite_eq_left h1, ite_eq_left h2, map_one, one_mul, Complex.one_re, le_refl]

end Quartic5.Supply

end
end

section

/-! A short displacement in a common residue class preserves the bulk of the box. The loss is controlled for one specified label as well as for the pooled mean. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Supply

open Fejer Edge Residue Cell Orders Overlap Balance

variable {η t τ : ℝ} {M : Level} {E N T : ℕ}

variable [NeZero E] [NeZero M]

theorem outside_top (r : Root t) (hη : regular η) (z : Quad) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (he : 2 ∣ E) (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N →
      ∀ (x : Residue.Ring M) (j : Orders.Label E) (W : Finset (Freq N)),
      (∀ ξ : Freq N, 1-τ^2 ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ →
        1/2 ≤ Cell.rms (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ) → ξ ∈ W) →
      (𝔼 ξ : Freq N, if ξ ∈ W then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
        τ^2 * rate M T ^ 2 * share M T := by
  have hη' : 0 < η/2 := half_pos hη.1
  have hbd := (boundary_limit hη' (level_pos M)).eventually
    (gt_mem_nhds (show 0 < τ^4/2 by positivity))
  filter_upwards [pool3_short r hη z, r.packet_pos hη (labelMap_surjective E),
    r.packet_balanced hη (labelMap_surjective E) (show 0 < τ^2/2 by positivity),
    pad_double hη,hbd,eventually_gt_atTop 1] with T hv hpos hrat hD hb ht N hN hlt x j W hW
  let D := pad (η/2) T
  let U := pool3 t η T
  let q := poolLabel (labelMap E)
  have ht' : 0 < T := by omega
  have hd : D ≤ T := pad_le hη' ht'
  have hd' : 2*(pad η T:ℝ) ≤ D := by
    refine hD.trans ?_
    unfold D pad
    rw [show (1:ℝ)-η = 1-2*(η/2) by ring]
    exact Nat.le_ceil _
  obtain ⟨l,hl⟩ := pick_lift U z q hv (fun _ hu => step_label he hM z hu)
  let w : Freq N → ℝ := fun ξ => if ξ ∈ W then 0 else τ^2
  have hj : (Cell.packet q U j).Nonempty := card_pos.mp (hpos _)
  have hu := hj.mono (show Cell.packet q U j ⊆ U from filter_subset _ _)
  have hw (ξ : Freq N) : w ξ ≤ 2*(1-Cell.anchor z q U l ξ) + 2*(1-‖Cell.coeff z q U ξ j‖) := by
    have ha := anchor_le z q U l ξ hu
    have ha1 : Cell.anchor z q U l ξ ≤ 1 := ha.trans (min_le_left _ _)
    have ha2 : Cell.anchor z q U l ξ ≤ Cell.rms (adjusted z q U ξ) := ha.trans (min_le_right _ _)
    have hn := coeff_bound z q U ξ j
    unfold w
    split
    · linarith only [ha1,hn]
    · rename_i hnot
      have hne : ¬ (1-τ^2 ≤ ‖adjusted z q U ξ j‖ ∧ 1/2 ≤ rms (adjusted z q U ξ)) :=
        fun h => hnot (hW _ h.1 h.2)
      rcases not_and_or.mp hne with hk|hk
      · have hr : 1-τ^2/2 ≤ |ratio q U j| := by
          have hj' : |ratio q U j-1| < τ^2/2 := hrat _
          linarith only [(abs_lt.mp hj').1,le_abs_self (ratio q U j)]
        rw [adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hk
        linarith only [ha1,not_le.mp hk,
          mul_le_mul_of_nonneg_right hr (norm_nonneg (coeff z q U ξ j)),
          mul_le_mul_of_nonneg_left hn (sq_nonneg τ)]
      · nlinarith only [ha2,hn,not_le.mp hk,hτ,hτ']
  have hsub : bulk M (T-D) x ⊆ bulk M T x :=
    filter_subset_filter _ (cube_subset (Nat.sub_le _ _))
  have hJ := leak_pair z q l j hj hsub
    (fun v hv' _ hy => bulk_core hd hy ((hl v hv').1.trans hd') (hl v hv').2)
    1 (fun _ hy => (bulk_mem.mp hy).1)
    (by exact_mod_cast (show 2*T<N by omega)) w hw
  have hc : charge w (fun ξ => (1:ℝ) * Edge.wave (bulk M T x) ξ) =
      τ^2 * (𝔼 ξ : Freq N, if ξ ∈ W then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) := by
    rw [charge,mul_expect]
    refine expect_congr rfl fun ξ _ => ?_
    simp only [Complex.ofReal_one,one_mul,w]
    split <;> ring
  rw [hc] at hJ
  have hk : 2*(rate M T ^2 + 1) * padCost M T D < τ^4/2 * budget M T :=
    (div_lt_iff₀ (budget_pos (level_pos M) ht)).mp hb
  rw [budget] at hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hτ)
  linarith only [hJ,bulk_shell_bound ht' hd x,hk,
    mul_nonneg (sq_nonneg (rate M T)) (padCost_nonneg M T D)]

end Quartic5.Supply

end
end

section

/-! A Schur row estimate for the physical profile yields a strict spectral norm bound after subtracting the uniform measure on the residue class. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Supply

open Edge Balance

variable {N T : ℕ} {M : Level} [NeZero N] [NeZero M]

lemma pad_relative {η : ℝ} (hη : 0 < η) (M : Level) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, padCost M T (pad η T) ≤ ε * share M T := by
  have hb := (boundary_limit hη (level_pos M)).eventually (gt_mem_nhds hε)
  filter_upwards [hb,(rate_zero M).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_gt_atTop 1] with T h hr ht
  have h' := (div_lt_iff₀ (budget_pos (level_pos M) ht)).mp h
  have hp := padCost_nonneg M T (pad η T)
  have hs := share_pos (level_pos M) T
  have hu : rate M T ^ 2 ≤ 1 := by nlinarith only [hr,rate_pos (level_pos M) ht]
  unfold budget at h'
  linarith only [h',hp,mul_nonneg (sq_nonneg (rate M T)) hp,
    mul_le_mul_of_nonneg_right hu (mul_pos hε hs).le]

omit [NeZero M] in
lemma adjust_miss {V : Finset Quad} (hV : V.Nonempty)
    (hN : 32*T < N) (x : Residue.Ring M) {D : ℕ} (hT : 0 < T) (hd : D ≤ T)
    (hr : ∀ v ∈ V, ∀ w ∈ V, ‖v-w‖ ≤ (D:ℝ))
    (hc : ∀ v ∈ V, ∀ w ∈ V, Residue.res M v = Residue.res M w) :
    miss (averaging (N:=N) V) (Edge.wave (bulk M T x)) ≤ padCost M T D := by
  have hu := averaging_core hV hN x hd hr hc
  have hm := bulkSignal_mass hN x
  have hd' := bulk_shell_bound hT hd x
  let J := Edge.wave (N:=N) (bulk M T x)
  calc
    _ ≤ 𝔼 ξ, (‖J ξ‖^2 - averaging V ξ * ‖J ξ‖^2) := by
      refine expect_le_expect fun ξ _ => ?_
      rw [← one_sub_mul]
      have ha := averaging_le hV ξ
      have h0 : 0 ≤ averaging V ξ := sq_nonneg _
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr ha)]) (sq_nonneg _)
    _ ≤ _ := by
      rw [expect_sub_distrib]
      unfold J
      linarith only [hu,hm,hd']

section Scalar

variable {Ω : Type*} [Fintype Ω]

lemma transfer_scalar (a : Ω → ℝ) (F J : Ω → ℂ) {s B ε : ℝ}
    (ha : ∀ i, a i ≤ 1) (hs : 0 < s) (he : 0 < ε)
    (h1 : s * charge a F ≤ 1.68) (h2 : energy J ≤ 1.01 * s)
    (h3 : 0.999 ≤ mixed F J) (h4 : ε * B ≤ 0.01) (h5 : energy F ≤ B/s)
    (h6 : miss a J ≤ 0.01*ε*s) :
    s * (𝔼 i, a i * ‖F i - (s:ℂ)⁻¹ * J i‖^2) ≤ 0.72 := by
  let Y := fun i => (s:ℂ)⁻¹ * J i
  have hY (i) : ‖Y i‖^2 = (s⁻¹)^2 * ‖J i‖^2 := by
    unfold Y
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
      mul_pow]
  have hm (i) : pair (F i) (Y i) = s⁻¹ * pair (F i) (J i) := by
    simp only [Y,pair,map_mul,Complex.conj_ofReal,← Complex.ofReal_inv]
    rw [mul_left_comm,Complex.re_ofReal_mul]
  have hJ : s * energy Y ≤ 1.01 := by
    simp only [energy,hY,← mul_expect,←mul_assoc]
    rw [show s*(s⁻¹)^2 = s⁻¹ by field_simp,inv_mul_le_iff₀ hs,mul_comm s]
    exact h2
  have hX : 0.999 ≤ s * mixed F Y := by
    simpa only [mixed,hm,← mul_expect,mul_inv_cancel_left₀ hs.ne'] using h3
  have hF : s * (ε * energy F) ≤ 0.01 := by
    rw [mul_left_comm]
    rw [mul_comm s (energy F)]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp h5) he.le).trans h4
  have hB : s * (ε⁻¹ * miss a Y) ≤ 0.01 := by
    have hn : miss a Y = (s⁻¹)^2 * miss a J := by
      unfold miss
      rw [mul_expect]
      exact expect_congr rfl fun i _ => by rw [hY]; ring
    rw [hn,show s*(ε⁻¹*((s⁻¹)^2*miss a J)) = (miss a J)/(ε*s) by field_simp]
    rw [div_le_iff₀ (by positivity),←mul_assoc]
    exact h6
  have h := mul_le_mul_of_nonneg_left (residual F Y he a ha) hs.le
  change s * charge a (F-Y) ≤ _
  linarith only [h,h1,hJ,hX,hF,hB]

end Scalar

theorem row_transfer (K η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T<N →
      ∀ (x : Residue.Ring M) (V : Finset Quad) (S : Edge.Grid N → ℂ),
      V.Nonempty →
      (∀ v ∈ V, ∀ w ∈ V, ‖v-w‖ ≤ (T:ℝ)^(1-η)) →
      (∀ v ∈ V, ∀ w ∈ V, Residue.res M v = Residue.res M w) →
      (∀ y, S y ≠ 0 → ∃ u ∈ bulk M T x, Edge.reduce N u = y) →
      0.999 ≤ ∑ y, (S y).re →
      (∑ y, ‖S y‖^2) ≤ K / share M T →
      share M T * (𝔼 v ∈ V, 𝔼 w ∈ V, ∑ y, ‖S y‖ * ‖S (y+Edge.reduce N (v-w))‖) ≤ 1.68 →
      share M T * (𝔼 ξ : Freq N, ‖𝔼 v ∈ V, ξ (Edge.reduce N v)‖^2 *
        ‖Fejer.wave S ξ-(share M T:ℂ)⁻¹*Edge.wave (bulk M T x) ξ‖^2) ≤ 0.72 := by
  let ε := 0.01 / (|K|+1)
  have he : 0 < ε := by unfold ε; positivity
  have hK : ε*K ≤ 0.01 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self K).trans
      (le_add_of_nonneg_right zero_le_one)) he.le).trans ?_
    unfold ε
    rw [div_mul_cancel₀ _ (by positivity)]
  filter_upwards [pad_relative (half_pos hη) M (show 0 < 0.01*ε by positivity),
    pad_relative (half_pos hη) M (show (0:ℝ)<0.01 by norm_num),eventually_gt_atTop 0]
    with T hb hb' ht N hn hN x V S hv hr hc hs hm hl hu
  have hp := share_pos (level_pos M) T
  let D := pad (η/2) T
  have hd : D ≤ T := pad_le (half_pos hη) ht
  have hr' (v) (hv : v ∈ V) (w) (hw : w ∈ V) : ‖v-w‖ ≤ (D:ℝ) := by
    refine (hr _ hv _ hw).trans ?_
    unfold D pad
    rw [show (1:ℝ)-η = 1-2*(η/2) by ring]
    exact Nat.le_ceil _
  refine transfer_scalar (averaging V) (Fejer.wave S) (Edge.wave (bulk M T x))
    (averaging_le hv) hp he ?_ ?_ ?_ hK ?_ ((adjust_miss hv hN x ht hd hr' hc).trans hb)
  · exact (mul_le_mul_of_nonneg_left (averaging_mass_le V S) hp.le).trans hu
  · rw [energy,bulkSignal_mass hN]
    have h : bulk M T x ⊆ bulk M (T+D) x := filter_subset_filter _ (cube_subset (by omega))
    refine (Nat.cast_le.mpr (card_le_card h)).trans ((bulk_upper ht hd x).trans ?_)
    linarith only [show padCost M T D ≤ 0.01*share M T from hb']
  · simpa only [mixed,pair,← Complex.re_expect,bulkSignal_mixed hN hs,Complex.re_sum] using hm
  · rwa [energy,wave_mass]

end Quartic5.Supply

end
end
