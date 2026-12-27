import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BasisMean
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.AnchorCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from EndpointLoss and ChannelTest in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Finset Filter Cubic81.Rank NineCM.Edge
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

variable {N M : ℕ} [NeZero N] {R A B H a κ d V : ℝ} {F : Freq N → ℂ}

theorem Spread.maximal (h : Spread M R A B F) (ha : 0 < A) (x : Grid N) :
    ‖synth F x‖ ≤ B / A := by
  rw [div_eq_mul_inv]
  refine Cubic81.Fejer.Envelope.bound h (fun G => ‖synth G x‖) (by positivity) ?_ ?_ ?_ ?_
  · simp [synth]
  · intro P Q
    have hs : synth (P+Q) x = synth P x + synth Q x := by
      simp [synth,add_mul,expect_add_distrib]
    rw [hs]
    exact norm_add_le _ _
  · intro c P
    have hs : synth (c • P) x = c * synth P x := by
      simp only [synth,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_expect]
    rw [hs,norm_mul]
  · rintro c z ⟨s,β,P,hs,_,hβ,hp,rfl⟩
    rw [synth_circle_mul]
    refine (Cubic81.Fejer.norm_expect_le_avg _ _).trans ?_
    simp only [norm_mul,hβ,one_mul,id_eq,expect_eq_sum_div_card,← div_eq_mul_inv]
    have he : (∑ y, ‖synth P (x-y)‖) = anorm P :=
      Equiv.sum_comp (Equiv.subLeft x) (fun y => ‖synth P y‖)
    have h₀ := (sum_le_sum_of_subset_of_nonneg (f := fun y => ‖synth P (x-y)‖)
      (subset_univ s) (fun _ _ _ => norm_nonneg _)).trans (he.trans_le hp.mass)
    exact (div_le_div_of_nonneg_right h₀ (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left hp.pos ha hs)

end NineCM.Fejer
end

namespace NineCM.Extreme
export Cubic81.Extreme (Tiny Gate loss loss_nonneg selected High topLayer mask amount retainedWave
  signal mask_eq amount_eq retained_pair signal_wave mixed_average displacement selected_lower selected_le)
end NineCM.Extreme

section

/-! Data returned by the endpoint argument for one label and one residue class. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace NineCM.Extreme
open Edge Fejer Supply Orders

variable {R T M N : ℕ} [NeZero N]

/-- Physical conditions on the product test. -/
structure Test (R M T : ℕ) (ζ τ C : ℝ) (x : Residue.Ring M)
    (S : Grid N → ℂ) : Prop where
  bound : ∀ y, ‖S y‖ ≤ C / (rate M T * share M T)
  points : ∀ y, S y ≠ 0 →
    (∃ v ∈ box3 T, Residue.res M v = x ∧ reduce N v = y ∧ ¬good v) ∧
    SievePair.sigma N R T ζ y = (SievePair.density R T ζ)⁻¹ ∧
    1/2 ≤ SievePair.weight N R T ζ (1-τ) y


end NineCM.Extreme
end
end

section

/-! The comparison with a common sieve level for the retained layers. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Extreme
open Fejer Edge Supply Orders NineCM.Field

variable {ι : Type} [Fintype ι] {α : ι → ℝ}
  {τ a u ζ K c C κ e : ℝ} {R T N M : ℕ}

lemma trim_piece [NeZero N] {f : Grid N → ℂ} {x : O} {d d' : ℝ}
    (h : SievePair.Piece R T M x ζ u K c C κ d f) (hT : 2 ≤ T) (hd : d' ≤ d) :
    SievePair.Piece R T M x ζ u K c C κ d' f :=
  ⟨h.main.weaken (fun _ _ _ hh => le_trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add_left hd _) (spanSize_pos hT).le)) hh) le_rfl,h.short,h.wave⟩

lemma test_points [NeZero N] [DecidableEq (Residue.Ring M)]
    {x : Residue.Ring M} {S : Grid N → ℂ} (h : Test R M T ζ τ C x S)
    (hN : 32*T < N) (y : Grid N) (hy : S y ≠ 0) :
    Packet.single N M T x y = 0 ∧
      SievePair.sigma N R T ζ y = (SievePair.density R T ζ)⁻¹ ∧
      1/2 ≤ SievePair.weight N R T ζ (1-τ) y := by
  obtain ⟨⟨v,hv,_,rfl,hg⟩,hh⟩ := h.points y hy
  refine ⟨?_,hh⟩
  rw [Packet.single_mem hN x (by linarith [box_mem.mp hv,Nat.cast_nonneg (α:=ℝ) T])]
  exact ite_eq_right fun h₀ => hg (primeBox_mem.mp (mem_filter.mp h₀).1).2.1

def Second (R T M N : ℕ) [NeZero N] [DecidableEq (Residue.Ring M)]
    (ζ u K c C κ a τ : ℝ) (α : ι → ℝ) : Prop :=
  ∀ x : O, IsUnit (Ideal.Quotient.mk (modulus M) x) →
    ∀ φ : ι → Freq N → ℝ, Gate α φ →
      let X := Ideal.Quotient.mk (modulus M) x
      let F := Packet.single N M T X
      (∀ i, SievePair.Piece R T M x ζ u K c C κ (α i) (piece F φ i)) →
      (2-7*τ)*budget M T ≤ amount F τ α φ →
      amount F τ α φ ≤ (2+a)*budget M T →
      ∀ {B : ℝ}, 0 < B → ∀ {S : Grid N → ℂ}, Test R M T ζ τ B X S →
        (∑ y, ‖S y‖ * ‖signal F (rate M T) τ α φ y‖^2) ≤ 60*B*τ

theorem second_at [NeZero N] [DecidableEq (Residue.Ring (mainModulus R))]
    (h : Tiny a τ) (hu : 0 < u) (hut : u ≤ 1-τ)
    (he : e ≤ a) (hn : (Fintype.card (High τ α) : ℝ)^2 * e ≤ a)
    (hT : 2 ≤ T) (hN : 32*T < N)
    (hdiag : (1-τ) * SievePair.covariance R T ζ (1-τ) (1-τ) *
      SievePair.density R T ζ ≤ (2+e) * rate (mainModulus R) T)
    (hmass : ∀ x : Residue.Ring (mainModulus R), IsUnit x →
      (∑ y, ‖Packet.single N (mainModulus R) T x y‖^2) ≤
        (1+a)*share (mainModulus R) T*rate (mainModulus R) T)
    (hr : SievePair.Ready R T N ζ u K c C κ e) :
    Second R T (mainModulus R) N ζ u K c C κ a τ α := by
  intro x hx φ hg X F hpiece hi ho B hB S hS
  let d := 1-τ
  have hd : d ∈ Set.Icc u 1 := ⟨hut,sub_le_self _ h.pos.le⟩
  have hm := mainModulus_pos R
  have hp := rate_pos hm hT
  have hs := share_pos hm T
  have hcov : SievePair.Diag R T ζ d :=
    hdiag.trans (mul_le_mul_of_nonneg_right (by linarith only [he,h.small_a]) hp.le)
  have hpiece' (i : High τ α) : SievePair.Piece R T (mainModulus R) x ζ u K c C κ d
      (piece F (topLayer τ α φ) i) :=
    trim_piece (hpiece i.val) hT (mem_filter.mp i.property).2
  have hρ := SievePair.density_pos R T ζ
  refine h.product_test hp hs hB hρ (SievePair.sigma N R T ζ)
    (SievePair.weight N R T ζ d) (retainedWave F τ α φ) F S hr.positive
    (hr.on_prime d hd X) (test_points hS hN) hS.bound (hmass X hx)
    (retained_pair F τ α φ) ?_ hi ho
  refine screened_fixed F (φ := topLayer τ α φ) ⟨hu.le.trans hd.1,hd.2⟩
    (fun i => hg.nonneg i.val) (hg.top_total τ) (SievePair.rough R T ζ)
    (fun P hP => SievePair.rough_prime P hP) (Sieve.selLevel d T)
    (SievePair.sigma N R T ζ) (SievePair.weight N R T ζ d) hp hρ hs he hn hdiag ?_
  exact fun i j => hr.pair hx hd hd hcov hcov (hpiece' i) (hpiece' j)

def precision (τ a : ℝ) (α : ι → ℝ) :=
  a / ((Fintype.card (High τ α) : ℝ)^2 + 1)

lemma precision_pos (ha : 0 < a) (τ : ℝ) (α : ι → ℝ) :
    0 < precision τ a α := by unfold precision; positivity

theorem second_late (h : Tiny a τ) (hu : 0 < u) (hut : u ≤ 1-τ)
    (he : 0 < e) (he' : e ≤ precision τ a α) (hK : 1 ≤ K) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, Packet.Diagonal R ζ e →
      ∀ c C κ : ℝ, 0 < c → K ≤ C → 0 ≤ κ → κ ≤ Band.gain u / 100 →
      ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring (mainModulus R))],
        32*T < N → Second R T (mainModulus R) N ζ u K c C κ a τ α := by
  have hd : 1-τ ≤ 1 := sub_le_self _ h.pos.le
  have ha := (le_div_iff₀ (by positivity :
    0 < (Fintype.card (High τ α) : ℝ)^2 + 1)).mp he'
  have hea : e ≤ a := by linarith only [ha,mul_nonneg he.le (sq_nonneg (Fintype.card (High τ α) : ℝ))]
  filter_upwards [SievePair.ready hK hζ hu (hut.trans hd) he] with R hr
  intro hdiag c C κ hc hC hκ₀ hκ
  filter_upwards [hr c C κ hc hC hκ₀ hκ,hdiag (1-τ) (hu.trans_le hut),
    Packet.single_bounds h.apos (mainModulus_pos R),eventually_ge_atTop 2]
    with T ht hdT hm hT N _ _ hN
  exact second_at h hu hut hea (by linarith only [ha,he]) hT hN
    (hdT (Sieve.smallLimit T) (T^4) (Sieve.selLevel_bound hd (by omega)))
    (fun X hX => (hm N hN X hX).1) (ht N hN)

end NineCM.Extreme

end
end

section

/-! The box indicator as the constant term on the residue class. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
namespace NineCM.Extreme
open Fejer Edge Supply Orders

variable {a τ t η : ℝ} {z : Triple} {M E T N : ℕ} [NeZero N]

lemma bulk_late [NeZero M] (ht : 0 < τ) :
    ∀ᶠ T : ℕ in atTop, ∀ x : Residue.Ring M,
      ((bulk M T x).card : ℝ) ≤ (1+τ)*share M T := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (24*(M:ℝ)^7/τ))] with T hT x
  have hh : 24*(M:ℝ)^7 ≤ τ*(2*T+1) := by
    linarith only [(div_le_iff₀ ht).mp hT,ht,mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) T)]
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hb : 24*(2*(T:ℝ)+1)^5*M ≤ τ*share M T := by
    rw [share,volume,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2*(T:ℝ)+1)^5 by positivity)]
  linarith only [hb,(le_abs_self _).trans (bulk_error T x)]

lemma prime_lower (ht : 0 < τ) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ [DecidableEq (Residue.Ring M)]
      (x : Residue.Ring M), IsUnit x → (1-τ/2)*share M T*rate M T ≤
        ((Cell.part (Residue.res M) (primeBox T) x).card : ℝ) := by
  let _ : NeZero M := ⟨hm.ne'⟩
  let _ : Finite (Residue.Ring M) := Residue.finite M
  have hu : ∀ᶠ T : ℕ in atTop, ∀ x : Residue.Ring M, IsUnit x →
      (1-τ/2)*share M T*rate M T ≤
        ((Cell.part (Residue.res M) (primeBox T) x).card : ℝ) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun hx => ?_
    filter_upwards [eventually_gt_atTop (1:ℕ),
      (cut_relative hm hx).eventually (lt_mem_nhds (by linarith : 1-τ/2 < 1))]
      with T hT h
    have hh := (lt_div_iff₀ (mul_pos (rate_pos hm hT) (share_pos hm T))).mp h
    exact (le_of_eq (by ring)).trans hh.le
  filter_upwards [hu] with T hT dec
  have hd : dec = Classical.typeDecidableEq _ := Subsingleton.elim _ _
  subst dec
  exact hT

variable [NeZero E] [DecidableEq (Residue.Ring M)]

lemma prime_inner (hN : 32*T<N) (x : Residue.Ring M) :
    (𝔼 ξ, Cubic81.Fejer.wave (Packet.single N M T x) ξ * conj (Edge.wave (bulk M T x) ξ)).re =
      ((Cell.part (Residue.res M) (primeBox T) x).card:ℝ) := by
  have hs (y : Grid N) (hy : Packet.single N M T x y ≠ 0) :
      ∃ v ∈ bulk M T x, reduce N v = y := by
    obtain ⟨v,hv,he⟩ := Packet.single_support hy
    exact ⟨v,bulk_mem.mpr ⟨Packet.part_small hv,(mem_filter.mp hv).2⟩,he⟩
  rw [bulkSignal_mixed hN hs,Complex.re_sum,← Packet.single_norm_pow hN x (show 0 < 2 by decide)]
  exact sum_congr rfl fun y _ => by unfold Packet.single; split <;> simp


end NineCM.Extreme
end
end

section

/-! First moment of a spread test and the volume of the retained frequencies. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Extreme
open Fejer Edge
open Cubic81.Fejer.Trials

variable {M N : ℕ} [NeZero N] {A B R : ℝ}

lemma spread_mean {F : Freq N → ℂ} (h : Spread M R A B F) (ha : 0 < A) :
    ‖𝔼 ξ, F ξ‖ ≤ B / A := by
  simpa only [synth,neg_zero,AddChar.map_zero_eq_one,mul_one] using h.maximal ha 0

lemma center_mean [Fintype (Residue.Ring M)] (hd : M ∣ N) (f : Freq N → ℝ) :
    (𝔼 ξ, center hd f ξ) = 𝔼 ξ, f ξ := by
  have h := center_synth hd f 0
  simp only [synth,map_zero,ite_true,neg_zero,AddChar.map_zero_eq_one,mul_one,
    ← Complex.ofReal_expect] at h
  exact Complex.ofReal_injective h

variable {u δ κ L r V d τ : ℝ} {b p J f : Freq N → ℝ}
  {l : Layers u δ} {i : Index u} {n : ℕ}

lemma weight_volume [Fintype (Residue.Ring M)] (hd : M ∣ N)
    (l : Layers u δ) (h : PolynomialInput r B u b p f)
    (hJ : Captured M R L (alpha i+u) κ d V f J) (n : ℕ) :
    (𝔼 ξ, l.weight hd n b p i J ξ) ≤
      Real.exp (2*(κ*L)) / Real.exp ((alpha i+u)*L) := by
  rw [Layers.weight,center_mean]
  have hs := spread_mean hJ.spread (Real.exp_pos _)
  rw [← Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs] at hs
  refine le_trans ?_ ((le_abs_self _).trans hs)
  refine expect_le_expect fun ξ _ => ?_
  have h₀ := (pad_range l.k (h.bound ξ)).2
  have h₁ := band_range l.R n u (h.range ξ) i.val
  simp only [Layers.raw,Layers.base,Pi.mul_apply,← mul_assoc]
  exact mul_le_of_le_one_left (hJ.range ξ).1
    ((mul_le_of_le_one_left h₁.1 h₀).trans h₁.2)

variable {ι Δ : Type} [Fintype ι] [Fintype Δ]

lemma level_count {s : Finset ι} {φ : ι → Δ → ℝ} {m ε D : ℝ}
    (hφ : ∀ i ξ, 0 ≤ φ i ξ) (hm : ∀ i ∈ s, (𝔼 ξ, φ i ξ) ≤ m)
    (hm₀ : 0 ≤ m) (he : 0 < ε) (hD : (Fintype.card ι:ℝ)*m ≤ D*ε) :
    (𝔼 ξ, if ξ ∈ univ.filter (fun ξ => ε ≤ ∑ i ∈ s, φ i ξ) then (1:ℝ) else 0) ≤ D := by
  apply le_of_mul_le_mul_right _ he
  rw [expect_mul]
  calc
    _ ≤ 𝔼 ξ, ∑ i ∈ s, φ i ξ := by
      refine expect_le_expect fun ξ _ => ?_
      split
      · rename_i hh
        rw [one_mul]
        exact (mem_filter.mp hh).2
      rw [zero_mul]
      exact sum_nonneg fun i _ => hφ i ξ
    _ ≤ ∑ _i ∈ s, m := by rw [expect_sum_comm]; exact sum_le_sum hm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ s)) hm₀).trans hD

lemma level_low {s : Finset ι} {w : ι → ℝ} {m ε : ℝ}
    (hm : ∀ i ∈ s, w i ≤ m) (hm₀ : 0 ≤ m) (he : (Fintype.card ι:ℝ)*m < ε) :
    ∑ i ∈ s, w i < ε := by
  have hu := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hu
  exact lt_of_le_of_lt
    (hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ s)) hm₀)) he

end NineCM.Extreme

end
end

section

/-! The threshold may lose any fixed power of the logarithm. -/
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Extreme
open Real Fejer Desieve

variable {τ κ₀ a u δ : ℝ}

def cut (T : ℕ) := ((spanSize T)^20)⁻¹

lemma saving {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * exp (-d * (spanSize T)^r) < cut T := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20/r) d hd).comp
    ((tendsto_rpow_atTop hr).comp spanSize_lim)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 2] with T ht hT
  change C * ((spanSize T ^ r)^(20/r) * exp (-d*spanSize T ^ r)) < 1 at ht
  have hL := spanSize_pos hT
  rw [← rpow_mul hL.le,show r*(20/r) = 20 by field_simp,
    show (20:ℝ) = ((20:ℕ):ℝ) by norm_num,rpow_natCast] at ht
  rw [cut,← one_div,lt_div_iff₀ (pow_pos hL 20)]
  exact lt_of_eq_of_lt (by ring) ht

structure Room (l : Layers u δ) (τ κ₀ : ℝ) (T : ℕ) : Prop where
  pos : 0 < cut T
  low : cut T ≤ 1-2*τ
  leak : (Fintype.card (Index u):ℝ)*l.leakage (rounds T) < cut T
  count : (Fintype.card (Index u):ℝ)*exp (-(1-τ)*spanSize T) ≤
    (T:ℝ)^(-6+κ₀)*cut T

theorem room_late (h : Tiny a τ) (hk : 15*τ < κ₀) (l : Layers u δ) :
    ∀ᶠ T : ℕ in atTop, Room l τ κ₀ T := by
  let n := (Fintype.card (Index u):ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 < κ₀/6-τ := by linarith only [h.pos,hk]
  have hu := l.good.pos
  have hR := l.good.count
  have he : 0 < (u^2/2)*l.R := by positivity
  filter_upwards [saving hd zero_lt_one n,saving he (by norm_num : (0:ℝ)<0.384) (n*2),
    spanSize_lim.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2]
    with T hl he' hL hT
  have hp := spanSize_pos hT
  refine ⟨inv_pos.mpr (pow_pos hp _),?_,?_,?_⟩
  · have hpow : 2 ≤ (spanSize T)^20 :=
      hL.trans (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hL) (by decide))
    have hu' := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpow
    rw [one_div] at hu'
    exact hu'.trans (by linarith only [h.small])
  · have hn' : (spanSize T)^(0.384:ℝ) ≤ (rounds T:ℝ)^6 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ (spanSize T)^(0.064:ℝ))
        (Nat.le_ceil _) 6)
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
    refine lt_of_le_of_lt ?_ he'
    rw [Layers.leakage,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by rw [neg_mul]; linarith only [mul_le_mul_of_nonneg_left hn' he.le])
  · rw [rpow_one] at hl
    have hT' : 0 < (T:ℝ) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl.le
      (rpow_pos_of_pos hT' (-6+κ₀)).le)
    rw [rpow_def_of_pos hT',mul_left_comm _ n,← exp_add]
    exact le_of_eq (congrArg (fun v => n*exp v) (by unfold spanSize; ring))

end NineCM.Extreme

end
end
