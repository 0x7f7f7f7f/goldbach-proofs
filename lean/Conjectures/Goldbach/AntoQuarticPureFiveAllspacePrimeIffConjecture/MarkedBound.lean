import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ActualPairs
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalDensity
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ProjectScreen
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FourierTools
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.PrimeReplacement
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
The two pointwise error terms in the pairing. Restriction to the physical
cell is performed before applying Cauchy's inequality.
-/
open Finset NumberField Filter Real
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.SievePair
open Quartic5.Field Supply Orders Sieve
open Edge (Grid)
open Band (Factors boundary gain cell)
open Fejer (Physical logSize logSize_lim logSize_pos)

variable {u ζ K c C κ ε : ℝ}

lemma discrepancy_bound (R : ℕ) (ζ : ℝ) (he : 0 < ε) (hu : 0 < u) (hK : 1 ≤ K) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {x : O} {a b : ℝ} {f g : Grid N → ℂ}
      {c C κ : ℝ}, 32*T < N → IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x) →
      Split R T ζ u a b → u ≤ a → u ≤ b →
      Piece R T (mainModulus R) x ζ u K c C κ a f →
      Piece R T (mainModulus R) x ζ u K c C κ b g →
      ‖(covariance R T ζ a b:ℂ) * form (discrepancy N R T ζ) f g‖ ≤ price R T ζ ε := by
  filter_upwards [error_price R ζ K he,eventually_ge_atTop 2] with T hfee ht
  intro N _ x a b f g c C κ hN hx hd ha hb hf hg
  have hm := mainModulus_pos R
  have hr := rate_pos hm ht
  have hk := zero_lt_one.trans_le hK
  have hi := (inv_pos.mpr (density_pos R T ζ)).le
  have h₀ := mul_nonneg hi (exp_pos (-((logSize T)^(0.03:ℝ)))).le
  have hcov : |covariance R T ζ a b| ≤ 1 :=
    selCov_abs_le_one rough_prime (level_pos ht (hu.le.trans ha)) (level_pos ht (hu.le.trans hb))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hcov).trans ?_
  have hw := clip_bound h₀ (fun _ h => err_bound hd hN hx h)
  rw [← clip_form _ (Band.physical_support hf.main)]
  exact (Desieve.l2_form (share_pos hm T).le h₀ (mul_pos hk hr).le (mul_pos hk hr).le
    hw hf.wave.energy hg.wave.energy).trans hfee

lemma short_term (R : ℕ) (ζ : ℝ) (he : 0 < ε) (hu : 0 < u)
    (hc : 0 < c) (hK : 1 ≤ K) (hC : K ≤ C) (hκ : κ ≤ gain u/100) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {x : O} {a b : ℝ} {f g : Grid N → ℂ},
      32*T < N → IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x) →
      Split R T ζ u a b →
      Piece R T (mainModulus R) x ζ u K c C κ a f →
      Piece R T (mainModulus R) x ζ u K c C κ b g →
      ‖form (shortKernel N R T ζ a b) f g‖ ≤ price R T ζ ε + price R T ζ ε := by
  have hm := mainModulus_pos R
  filter_upwards [short_price R ζ hc he hK hC,smallLimit_le,eventually_ge_atTop 2,
    Band.short_physical hu _ hm hκ he] with T hfee hY ht hb
  intro N _ x a b f g hN hx hd hf hg
  obtain ⟨F,hF,h₁⟩ := hf.short
  obtain ⟨G,hG,h₂⟩ := hg.short
  let W := shortKernel N R T ζ a b
  let s := cell N (mainModulus R) T x
  have hshort : ‖form W F G‖ ≤ price R T ζ ε :=
    (hb (K:=W) hN hd (size_upper hY) (liftRam_val hN _) h₁ h₂).trans (initial_price ht he)
  have hr := rate_pos hm ht
  have hk := zero_lt_one.trans_le hK
  have hC' := hk.trans_le hC
  have hd' : 0 ≤ C*rate (mainModulus R) T*exp (-c*(logSize T)^(0.384:ℝ)) := by positivity
  have hw := clip_bound (exp_pos _).le
    (s:=s) (W:=W) (fun _ h => short_bound hd hN hx h)
  have herr : ‖form W f g - form W F G‖ ≤ price R T ζ ε := by
    rw [← clip_form W (Band.physical_support hf.main),
      ← clip_form W (Band.physical_support h₁)]
    exact (Desieve.l2_difference (share_pos hm T).le (exp_pos _).le (mul_pos hk hr).le
      (mul_pos hk hr).le hd' hd' hw hf.wave.energy hg.wave.energy hF hG).trans hfee
  exact (norm_le_norm_sub_add (form W f g) (form W F G)).trans (add_le_add herr hshort)

lemma centered_term (hK : 1 ≤ K) (hζ : 0 < ζ) (hu : 0 < u) (hu' : u ≤ 1) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ c C κ : ℝ, 0 < c → 0 ≤ κ → κ ≤ gain u/100 →
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {x : O} {a b : ℝ} {f g : Grid N → ℂ},
      32*T < N → u ≤ a → u ≤ b → Diag R T ζ a → Diag R T ζ b →
      Piece R T (mainModulus R) x ζ u K c C κ a f →
      Piece R T (mainModulus R) x ζ u K c C κ b g →
      ‖(covariance R T ζ a b:ℂ) * form (centered N R T ζ) f g‖ ≤ price R T ζ ε := by
  filter_upwards [Desieve.remove_sigma hK hζ hu hu' (show 0 < ε*u/3 by positivity)] with R hr
  intro c C κ hc hk hk'
  have hκ : κ ≤ u/100 := by linarith [Band.gain_mul_le u]
  filter_upwards [hr _ (mainModulus_pos R) c C κ hc hk hκ,eventually_ge_atTop 2] with T h ht
  intro N _ x a b f g hN ha hb hd hd' hf hg
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (covariance_price ht hu ha hb hd hd' he)
  exact mul_le_mul_of_nonneg_left
    (h hN small_good (fun p hp => (small_good p hp).outside) small_upper
      (centered_val hN) (Band.physical_support hf.main) hf.wave hg.wave) (abs_nonneg _)

end Quartic5.SievePair

end
end

section

/-!
Uniform comparison on a unit class. The same order threshold is used
for the smoothed weight, the rough weight, and every approximation.
-/
open Finset NumberField Filter Real
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.SievePair
open Quartic5.Field Supply Orders Sieve
open Edge (Grid)
open Band (Factors boundary gain cell)
open Fejer (Physical logSize logSize_lim logSize_pos)

theorem ready {K ζ u ε : ℝ} (hK : 1 ≤ K) (hζ : 0 < ζ) (hu : 0 < u)
    (hu' : u ≤ 1) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ c C κ : ℝ, 0 < c → K ≤ C → 0 ≤ κ → κ ≤ gain u/100 →
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → Ready R T N ζ u K c C κ ε := by
  let e := ε/5
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [centered_term hK hζ hu hu' he'] with R hR
  intro c C κ hc hC hk hk'
  have hm := mainModulus_pos R
  filter_upwards [hR c C κ hc hk hk',split_late hu,smallLimit_le,eventually_ge_atTop 2,
    discrepancy_bound R ζ he' hu hK,short_term R ζ he' hu hc hK hC hk',
    Band.long_physical hu _ hm hk' he'] with T hcenter hd hY ht herr hshort hlong
  intro N _ hN
  have hu₀ : u ∈ Set.Icc u 1 := ⟨le_rfl,hu'⟩
  refine ⟨sigma_nonneg (hd R ζ u u hu₀ hu₀),?_,?_⟩
  · intro _ a ha x y hy
    exact sigma_weight_on (hd R ζ a a ha ha) hN hy
  intro x a b f g hx ha hb ha' hb' hf hg
  have hs := hd R ζ a b ha hb
  have h₁ : ‖form (longKernel N R T ζ a b) f g‖ ≤ price R T ζ e :=
    (hlong (K:=longKernel N R T ζ a b) hN ha hb hs (size_upper hY) (liftRam_val hN _)
      hf.main hg.main).trans (initial_price ht he')
  have h₂ := hshort hN hx hs hf hg
  have h₃ := herr hN hx hs ha.1 hb.1 hf hg
  have h₄ := hcenter hN ha.1 hb.1 ha' hb' hf hg
  change ‖form (difference N R T ζ a b) f g‖ ≤ price R T ζ ε
  rw [form_id hs hN (Band.physical_support hf.main)]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄) ?_
  rw [← add_assoc,price_sum,show 5*e=ε by unfold e; ring]

end Quartic5.SievePair

end
end

section

/-! The high-frequency gain for a prime packet in one unit residue class. -/

noncomputable section
open Filter
open scoped Classical BigOperators

namespace Quartic5.Packet

open Quartic5.Field Quartic5.Fejer Quartic5.Edge Quartic5.Supply Quartic5.Orders

theorem gain_with_pair_ready (ι : Type) [Fintype ι] (a : ι → ℝ) {u ε : ℝ}
    (ha : ∀ i, a i ∈ Set.Icc u 1) (hu : 0 < u) (hu₁ : u ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ (R : ℕ) (ζ K c C κ : ℝ), Diagonal R ζ e →
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring (mainModulus R))],
        32 * T < N → SievePair.Ready R T N ζ u K c C κ e →
        ∀ (x : O), IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x) →
        ∀ φ : ι → Freq N → ℝ, (∀ i ξ, 0 ≤ φ i ξ) → (∀ ξ, ∑ i, φ i ξ ≤ 1) →
        (∀ i, SievePair.Piece R T (mainModulus R) x ζ u K c C κ (a i)
          (piece (single N (mainModulus R) T (Ideal.Quotient.mk (modulus (mainModulus R)) x)) φ i)) →
        gain (single N (mainModulus R) T (Ideal.Quotient.mk (modulus (mainModulus R)) x)) a φ ≤
          (2 + ε) * budget (mainModulus R) T := by
  obtain ⟨e, he, he₁, habs⟩ := gain_le_budget_of_screened_comparison ι hε hε₁
  refine ⟨e, he, he₁, ?_⟩
  intro R ζ K c C κ hd
  let M := mainModulus R
  have hm : 0 < M := mainModulus_pos R
  have hdiagLate : ∀ᶠ T : ℕ in atTop, ∀ i,
      a i * SievePair.covariance R T ζ (a i) (a i) * SievePair.density R T ζ ≤ (2 + e) * rate M T := by
    refine Filter.eventually_all.mpr fun i => ?_
    filter_upwards [hd (a i) (hu.trans_le (ha i).1), eventually_ge_atTop 1] with T ht hT
    exact ht (Sieve.smallLimit T) (T ^ 2) (Sieve.selLevel_bound (ha i).2 hT)
  filter_upwards [hdiagLate, single_bounds he hm, eventually_gt_atTop (1 : ℕ)] with T hdiag hmass hT
  intro N _ _ hN hready x hx φ hφ hφsum hpiece
  let x₀ : Residue.Ring M := Ideal.Quotient.mk (modulus M) x
  let F := single N M T x₀
  let U := SievePair.rough R T ζ
  let ρ := SievePair.density R T ζ
  let D (i : ι) := Sieve.selLevel (a i) T
  let σ := SievePair.sigma N R T ζ
  let v (i : ι) := SievePair.weight N R T ζ (a i)
  have hdiag' (i : ι) : SievePair.Diag R T ζ (a i) := (hdiag i).trans
    (mul_le_mul_of_nonneg_right (by linarith) (rate_pos hm hT).le)
  refine habs hm hT F a φ U ρ D σ v (fun i => ⟨hu.le.trans (ha i).1, (ha i).2⟩)
    hφ hφsum (fun P hP => SievePair.rough_prime P hP) (SievePair.density_pos R T ζ) hready.positive
    (fun y hy => ⟨(hready.on_prime u ⟨le_rfl, hu₁⟩ x₀ y hy).1,
      fun i => (hready.on_prime (a i) (ha i) x₀ y hy).2⟩) hdiag (hmass N hN x₀ hx).1 ?_
  intro i j
  exact hready.pair hx (ha i) (ha j) (hdiag' i) (hdiag' j) (hpiece i) (hpiece j)

theorem gain_eventually (ι : Type) [Fintype ι] (a : ι → ℝ) {u ε : ℝ}
    (ha : ∀ i, a i ∈ Set.Icc u 1) (hu : 0 < u) (hu₁ : u ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ∀ᶠ R : ℕ in atTop,
      Diagonal R ζ e → ∀ c C κ : ℝ, 0 < c → K ≤ C → 0 ≤ κ → κ ≤ Band.gain u / 100 →
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring (mainModulus R))],
        32 * T < N → ∀ (x : O), IsUnit (Ideal.Quotient.mk (modulus (mainModulus R)) x) →
        ∀ φ : ι → Freq N → ℝ, (∀ i ξ, 0 ≤ φ i ξ) → (∀ ξ, ∑ i, φ i ξ ≤ 1) →
        (∀ i, SievePair.Piece R T (mainModulus R) x ζ u K c C κ (a i)
          (piece (single N (mainModulus R) T (Ideal.Quotient.mk (modulus (mainModulus R)) x)) φ i)) →
        gain (single N (mainModulus R) T (Ideal.Quotient.mk (modulus (mainModulus R)) x)) a φ ≤
          (2 + ε) * budget (mainModulus R) T := by
  obtain ⟨e, he, he₁, habs⟩ := gain_with_pair_ready ι a ha hu hu₁ hε hε₁
  refine ⟨e, he, he₁, ?_⟩
  intro K ζ hK hζ
  filter_upwards [SievePair.ready hK hζ hu hu₁ he] with R hR
  intro hd c C κ hc hC hκ₀ hκ
  filter_upwards [hR c C κ hc hC hκ₀ hκ, habs R ζ K c C κ hd] with T hready hg
  intro N _ _ hN
  exact hg N hN (hready N hN)

end Quartic5.Packet

end
end

section

/-! Separating the constants fixed before and after the arithmetic modulus. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Real (exp)
open Trials

variable {u δ B D K K₀ c V A L : ℝ} {l : Layers u δ} {n : ℕ}

def residual (u : ℝ) := 12 + ((levels u).card+1:ℝ)*(2*u)

theorem residual_le (hu : 0 < u) : 12 ≤ residual u :=
  le_add_of_nonneg_right (by positivity)

structure FixedBudget (l : Layers u δ) (K₀ D B K : ℝ) : Prop where
  one : 1 ≤ K
  fibre : K₀ ≤ K
  dense : D ≤ K
  positive : 0 < D
  total : (l.k:ℝ)*D*residual u ≤ K
  costs : ∀ n : ℕ, l.cost B n ≤ K * (1+(n:ℝ)^7)

theorem Layers.budget_exists (l : Layers u δ) (K₀ : ℝ) (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ K : ℝ, FixedBudget l K₀ D B K := by
  let Y := (l.k:ℝ)*3 + ((levels u).card+1:ℝ) * (l.R*(B+2)+1)
  let K := max (max (max 1 K₀) D) (max ((l.k:ℝ)*D*residual u) Y)
  refine ⟨K,?_,?_,?_,hD,?_,?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  intro n
  have hy : Y ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity))
  unfold Y Layers.cost bandCost
  linarith only [show 0 ≤ ((l.k:ℝ)*3+(levels u).card+1)*(n:ℝ)^7 by positivity,
    show 0 ≤ ((levels u).card+1:ℝ)*(l.R*(B+2)) by positivity]

theorem FixedBudget.packet (h : FixedBudget l K₀ D B K) : (l.k:ℝ)*D ≤ K :=
  (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) h.positive.le)
    ((by norm_num : (1:ℝ) ≤ 12).trans (residual_le l.good.pos))).trans h.total

structure Decay (l : Layers u δ) (V c : ℝ) : Prop where
  positive : 0 < c
  stage : c ≤ u^2/2 * l.R
  detect : c ≤ u^2/(2*V)

theorem Layers.decay_exists (l : Layers u δ) (hV : 0 < V) : ∃ c : ℝ, Decay l V c := by
  have hu := l.good.pos
  have hR := l.good.count
  exact ⟨_,lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩

theorem Decay.missed_le (h : Decay l V c) {X Y : ℝ} (hx : 0 ≤ X) (hy : X ≤ Y) :
    missed u V Y ≤ 4 * exp (-c*X) := by
  unfold missed
  rw [neg_mul,neg_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul h.detect hy hx (h.positive.le.trans h.detect)))) (by norm_num)

theorem Decay.stage_bound (h : Decay l V c) (hn : L^(0.064:ℝ) ≤ (n:ℝ))
    (hL : 1 ≤ L) :
    l.leakage n ≤ 2 * exp (-c*L^(0.384:ℝ)) := by
  have hL₀ := zero_le_one.trans hL
  have hn' : L^(0.384:ℝ) ≤ (n:ℝ)^6 := by
    rw [show (0.384:ℝ) = (0.064:ℝ)*((6:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hL₀]
    exact pow_le_pow_left₀ (by positivity) hn _
  unfold Layers.leakage
  rw [neg_mul,neg_mul,neg_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul h.stage hn' (by positivity) (h.positive.le.trans h.stage)))) (by norm_num)

theorem Decay.stage_bound' (h : Decay l V c) (hn : L^(0.064:ℝ) ≤ (n:ℝ))
    (hL : 1 ≤ L) :
    l.leakage n ≤ 2 * exp (-c*L^(0.35:ℝ)) := by
  refine (h.stage_bound hn hL).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
      (neg_nonpos.mpr h.positive.le))) (by norm_num)

def shortFactor (l : Layers u δ) (n : ℕ) (V L : ℝ) :=
  2*l.leakage n + missed u V L + missed u V (L^(0.5:ℝ))

theorem Decay.short_bound (h : Decay l V c) (hn : L^(0.064:ℝ) ≤ (n:ℝ)) (hL : 1 ≤ L) :
    shortFactor l n V L ≤ residual u * exp (-c*L^(0.384:ℝ)) := by
  have hl := zero_le_one.trans hL
  have ha : L^(0.384:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (0.384:ℝ) ≤ 1 by norm_num)
  have hb : L^(0.384:ℝ) ≤ L^(0.5:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (residual_le l.good.pos) (Real.exp_pos _).le)
  unfold shortFactor
  linarith only [h.stage_bound hn hL,h.missed_le (by positivity) ha,
    h.missed_le (by positivity) hb]

end Quartic5.Fejer

end
end

section

/-! Numerical losses for the large experiment and its two shortened versions. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Real (exp)
open Desieve (leak degree rounds near)
open Trials

variable {u δ B D K K₀ c V A L η κ H₀ ε : ℝ} {l : Layers u δ} {n T : ℕ}

def during (u V A L : ℝ) : ℝ :=
  if near A L then 0 else missed u V (Desieve.height A)

def swapFactor (l : Layers u δ) (n : ℕ) (V A L : ℝ) :=
  2*l.leakage n + missed u V L + during u V A L + Layers.switchLoss u (degree A)

theorem Decay.swap_bound (h : Decay l V c) (hn : L^(0.064:ℝ) ≤ (n:ℝ)) (hL : 1 ≤ L)
    (hA : 0 ≤ A) :
    swapFactor l n V A L ≤ residual u * leak A L c := by
  have h₁ := h.stage_bound' hn hL
  have h₂ := h.missed_le (zero_le_one.trans hL) le_rfl
  have h₃ : during u V A L ≤ 4 * (if near A L then 0 else exp (-c*Desieve.height A)) := by
    unfold during
    split
    · simp
    exact h.missed_le (by unfold Desieve.height; positivity) le_rfl
  have he : (0:ℝ) ≤ if near A L then 0 else exp (-c*Desieve.height A) := by
    split <;> positivity
  have h₄ : (1/2:ℝ)^degree A ≤ leak A L c := by
    unfold leak
    linarith only [he,Real.exp_pos (-c*L^(0.35:ℝ)),Real.exp_pos (-c*L)]
  have ha : 0 ≤ ((levels u).card+1:ℝ)*(2*u) := by have := l.good.pos; positivity
  have hp := mul_le_mul_of_nonneg_left h₄ ha
  have hd : 2*l.leakage n + missed u V L + during u V A L ≤ 4 * leak A L c := by
    unfold leak
    linarith only [h₁,h₂,h₃,show 0 ≤ (1/2:ℝ)^degree A by positivity]
  unfold swapFactor residual Layers.switchLoss
  linarith only [hp,hd,Desieve.leak_nonneg A L c]

theorem main_rate {L : ℝ} (hL : 1 ≤ L) : L^(0.384:ℝ) ≤ L := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
    (show (0.384:ℝ) ≤ 1 by norm_num)

theorem Decay.goals (h : Decay l V c) :
    ∀ᶠ T : ℕ in atTop,
      Fintype.card (Index u) * (l.leakage (rounds T) + missed u V (logSize T)) ≤ u := by
  let a := (Fintype.card (Index u):ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hv : Tendsto (fun T => c*(logSize T)^(0.384:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.384)).comp logSize_lim).const_mul_atTop h.positive
  have hu := l.good.pos
  have hx : 0 < u / (6*(a+1)) := by positivity
  filter_upwards [logSize_lim.eventually (eventually_ge_atTop 1),
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hv).eventually (gt_mem_nhds hx)] with T ht hd
  have hl := zero_le_one.trans ht
  change exp (-(c*(logSize T)^(0.384:ℝ))) < _ at hd
  rw [←neg_mul] at hd
  have he := (lt_div_iff₀ (by positivity : 0 < 6*(a+1))).mp hd
  have hb := h.stage_bound (n := rounds T) (Nat.le_ceil _) ht
  have hm := h.missed_le (by positivity) (main_rate ht)
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hb hm) ha)
    (by linarith only [he,Real.exp_pos (-c*(logSize T)^(0.384:ℝ))])

theorem FixedBudget.radius (h : FixedBudget l K₀ D B K)
    (hs : Desieve.Heights η K κ H₀ ε T) (hn : n ≤ rounds T) :
    (2+l.cost B n) * (2*(T:ℝ)^(1-2*η)) ≤ (T:ℝ)/2 := by
  have hk := zero_le_one.trans h.one
  refine le_trans ?_ hs.radius
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl ((h.costs n).trans (by gcongr))

theorem FixedBudget.side (h : FixedBudget l K₀ D B K)
    (hs : Desieve.Heights η K κ H₀ ε T) (hn : n ≤ rounds T) :
    l.cost B n * (2*(T:ℝ)^(1-2*η)) ≤ (T:ℝ)/2 :=
  le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))
    (h.radius hs hn)

theorem FixedBudget.price (h : FixedBudget l K₀ D B K) (hc : 0 < κ)
    (hs : Desieve.Heights η K κ H₀ ε T) (hL : 1 ≤ logSize T) (hh : (logSize T)^(0.5:ℝ) ≤ L) :
    2*(κ*L) + l.cost B (rounds T) ≤ 4*κ*L := by
  have hp := (h.costs _).trans hs.work
  have ha : 0 ≤ κ*L := mul_nonneg hc.le
    ((Real.rpow_nonneg (zero_le_one.trans hL) _).trans hh)
  linarith only [hp,ha,mul_le_mul_of_nonneg_left hh hc.le]

end Quartic5.Fejer

end
end

section

/-! The quadratic factor transfers uniform approximation errors to the scale of the prime density. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Supply Quartic5.Field

variable {T : ℕ} {M : Level} {N E R : ℕ} [NeZero N] {z : Quad} {t η ζ D K C : ℝ}

/-- The component of the input with a prescribed frequency multiplier. -/
def applyWeight (F : Grid N → ℂ) (w : Freq N → ℝ) :=
  synth ((fun ξ => (w ξ:ℂ)) * wave F)

variable {F : Grid N → ℂ} {b w v : Freq N → ℝ}

def Energy (M : Level) (T : ℕ) (D : ℝ) (F : Grid N → ℂ) (b : Freq N → ℝ) :=
  (𝔼 ξ, ‖(b ξ:ℂ) * wave F ξ‖^2) ≤ share M T * (D*rate M T)^2

theorem packet_energy [NeZero E] [DecidableEq (Residue.Ring M)] {x : O}
    (hN : 32*T < N) (h : Packet.Control R T M E N t η ζ K D z x) :
    Energy M T D (Packet.single N M T (Ideal.Quotient.mk (modulus M) x))
      (Packet.score t η T E z) := by
  simpa only [Energy,Packet.single_wave hN,Packet.filteredWave,Pi.mul_apply,Cell.slice] using h.energy

theorem Energy.bound (h : Energy M T D F b) (_hC : 0 ≤ C) (hb : ∀ ξ, 0 ≤ b ξ)
    (hw : ∀ ξ, |w ξ| ≤ b ξ * C) :
    ∑ y, ‖applyWeight F w y‖^2 ≤ share M T * (C*D*rate M T)^2 := by
  rw [←wave_parseval]
  simp only [applyWeight,wave_synth,Pi.mul_apply]
  have he (ξ : Freq N) : ‖(w ξ:ℂ)*wave F ξ‖^2 ≤ C^2*‖(b ξ:ℂ)*wave F ξ‖^2 := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (hb ξ),←mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_right (hw ξ) (norm_nonneg _)
  refine (expect_le_expect (fun ξ _ => he ξ)).trans ?_
  rw [←mul_expect]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans_eq (by ring)

theorem applyWeight_sub (F : Grid N → ℂ) (w v : Freq N → ℝ) (y : Grid N) :
    applyWeight F (w-v) y = applyWeight F w y - applyWeight F v y := by
  simp only [applyWeight,synth,Pi.mul_apply,Pi.sub_apply,Complex.ofReal_sub,sub_mul,
    expect_sub_distrib]

theorem Energy.difference (h : Energy M T D F b) (hC : 0 ≤ C) (hb : ∀ ξ, 0 ≤ b ξ)
    (hw : ∀ ξ, |w ξ-v ξ| ≤ b ξ * C) :
    ∑ y, ‖applyWeight F w y-applyWeight F v y‖^2 ≤ share M T * (C*D*rate M T)^2 := by
  simpa only [applyWeight_sub] using h.bound (w := w-v) hC hb hw

theorem Energy.difference_le (h : Energy M T D F b) (hC : 0 ≤ C) (hD : 0 < D)
    (hm : 0 < M) (ht : 1 < T) (hb : ∀ ξ, 0 ≤ b ξ)
    (hw : ∀ ξ, |w ξ-v ξ| ≤ b ξ * C) {Z : ℝ} (hZ : C*D ≤ Z) :
    ∑ y, ‖applyWeight F w y-applyWeight F v y‖^2 ≤ share M T * (Z*rate M T)^2 := by
  have hr := rate_pos hm ht
  have hs := share_pos hm T
  refine (h.difference hC hb hw).trans ?_
  gcongr

theorem Energy.bound_le (h : Energy M T D F b) (hC : 0 ≤ C) (hD : 0 < D)
    (hm : 0 < M) (ht : 1 < T) (hb : ∀ ξ, 0 ≤ b ξ)
    (hw : ∀ ξ, |w ξ| ≤ b ξ * C) {Z : ℝ} (hZ : C*D ≤ Z) :
    ∑ y, ‖applyWeight F w y‖^2 ≤ share M T * (Z*rate M T)^2 := by
  have hr := rate_pos hm ht
  have hs := share_pos hm T
  refine (h.bound hC hb hw).trans ?_
  gcongr

end Quartic5.Fejer

end
end

section

/-! Inputs to the physical estimates at a fixed dyadic size. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Supply Quartic5.Field
open Desieve (leak degree rounds near)

variable {T : ℕ} {M : Level} {N E R : ℕ} [NeZero N] {z : Quad} {x : O}
  {t η ζ u δ κ V c D K₀ K B C ε H₀ : ℝ} {l : Layers u δ}
  {F : Grid N → ℂ} {b p f : Freq N → ℝ}

/-- The three physical consequences of the single residue-class input. -/
structure BasisData (R T : ℕ) (M : Level) (E : ℕ) (x : O) (ζ K₀ D : ℝ) (F : Grid N → ℂ)
    (b : Freq N → ℝ) : Prop where
  energy : Energy M T D F b
  slide : ∀ h : Grid N, tiny M ((T:ℝ)/2) h →
    Physical T M x (Packet.RegularFibre R T ζ K₀ (K₀*E)) (D*rate M T)
      (fun y => applyWeight F b (y-h))
  spread : ∀ {Y W : ℝ} {w : Freq N → ℝ},
    Spread M ((T:ℝ)/2) Y W (fun ξ => (w ξ:ℂ)) →
      Physical T M x (fun s _ => Y ≤ s.card) W (applyWeight F w)

theorem basis_late (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] [DecidableEq (Residue.Ring M)],
    32*T < N → ∀ {R E : ℕ} [NeZero E] {t η ζ K₀ D : ℝ} {z : Quad} {x : O},
    Packet.Control R T M E N t η ζ K₀ D z x →
    BasisData R T M E x ζ K₀ D (Packet.single N M T (Ideal.Quotient.mk (modulus M) x))
      (Packet.score t η T E z) := by
  filter_upwards [Band.spread_physical hm] with T hs
  intro N _ _ hn R E _ t η ζ K₀ D z x hp
  refine ⟨packet_energy hn hp,?_,?_⟩
  · intro v hv
    have he := hp.physical v hv
    have heq : wave (Packet.single N M T (Ideal.Quotient.mk (modulus M) x)) =
        (fun ξ : Freq N => Cell.slice (Residue.res M) (primeBox T) ξ
          (Ideal.Quotient.mk (modulus M) x)) := funext (Packet.single_wave hn _)
    simp only [applyWeight,heq]
    exact he
  intro Y W w hw
  exact hs x hw

def Window (T : ℕ) (H₀ ε H : ℝ) := H₀ ≤ H ∧ (H = logSize T ∨ H ≤ ε*logSize T)

def extent (T : ℕ) (η : ℝ) := (T:ℝ)^(1-2*η)

variable {hd : Supply.level N ≤ M}

/-- All assumptions shared by the individual layers. -/
structure Profile (l : Layers u δ) (hd : Supply.level N ≤ M) (T : ℕ)
    (η K₀ D B K ε H₀ κ V c : ℝ) (b p f : Freq N → ℝ) : Prop where
  modulus : 0 < M
  large : 2 ≤ T
  logs : 1 ≤ logSize T
  kpos : 0 < κ
  low : 0 < H₀
  fixed : FixedBudget l K₀ D B K
  decay : Decay l V c
  heights : Desieve.Heights η K κ H₀ ε T
  poly : PolynomialInput (2*extent T η) B u b p f
  stable : Stable hd b
  tests : ∀ H : ℝ, Window T H₀ ε H → ∀ i : Index u, ∃ J : Freq N → ℝ,
    Captured M (extent T η) H (alpha i+u) κ u V f J

namespace Profile

variable (h : Profile l hd T η K₀ D B K ε H₀ κ V c b p f)
  (base : BasisData R T M E x ζ K₀ D F b)

include h

theorem window_main : Window T H₀ ε (logSize T) :=
  ⟨h.heights.Hlow.trans h.heights.Hle, Or.inl rfl⟩

theorem window_short : Window T H₀ ε ((logSize T)^(0.5:ℝ)) :=
  ⟨h.heights.Hlow,Or.inr h.heights.Hhigh⟩

theorem window_far {A : ℝ} (hA : 200 ≤ A) (hL : A ≤ (logSize T)^(0.65:ℝ))
    (h' : ¬near A (logSize T)) : Window T H₀ ε (Desieve.height A) :=
  ⟨((h.heights.short A hA hL).2.2 h').1,Or.inr ((h.heights.short A hA hL).2.2 h').2⟩

theorem pos (ξ : Freq N) : 0 ≤ b ξ := (h.poly.bound ξ).1

include base

variable [Fintype (Residue.Ring M)]

theorem weight_energy (i : Index u) {J : Freq N → ℝ} (hJ : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1) :
    ∑ y, ‖applyWeight F (l.weight hd (rounds T) b p i J) y‖^2 ≤
      share M T * (K*rate M T)^2 := by
  apply base.energy.bound_le (Nat.cast_nonneg _) h.fixed.positive h.modulus h.large h.pos _
    h.fixed.packet
  intro ξ
  obtain ⟨hl,hu⟩ := l.weight_bounds h.poly h.stable (rounds T) i hJ ξ
  rwa [abs_of_nonneg hl]

end Profile
end Quartic5.Fejer

end
end

section

/-! The physical main term and its short-conductor approximation. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Supply Quartic5.Field
open Desieve (leak degree rounds near)
open Real (exp)

variable {T : ℕ} {M : Level} {N E R : ℕ} [NeZero N] {x : O}
  {η ζ u δ κ V c D K₀ K B C ε H₀ H A : ℝ} {l : Layers u δ}
  {F : Grid N → ℂ} {b p f J : Freq N → ℝ}
  {hd : Supply.level N ≤ M} {i : Index u} [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)]

namespace Profile

variable (h : Profile l hd T η K₀ D B K ε H₀ κ V c b p f)
  (base : BasisData R T M E x ζ K₀ D F b)

include h base

theorem direct
    (hJ : Captured M (extent T η) H (alpha i+u) κ u V f J)
    (hH : (logSize T)^(0.5:ℝ) ≤ H) :
    Physical T M x (fun s _ => exp ((alpha i+u)*H) ≤ s.card)
      (exp (4*κ*H)) (applyWeight F (l.weight hd (rounds T) b p i J)) :=
  base.spread (l.scaled h.poly h.stable hJ _ (h.fixed.radius h.heights le_rfl)
    (h.fixed.price h.kpos h.heights h.logs hH))

theorem shortened (hC : K ≤ C)
    (hJ : Captured M (extent T η) (logSize T) (alpha i+u) κ u V f J) :
    ∃ G : Grid N → ℂ,
      (∑ y, ‖applyWeight F (l.weight hd (rounds T) b p i J) y-G y‖^2) ≤
        share M T * (C*rate M T*exp (-c*(logSize T)^(0.384:ℝ)))^2 ∧
      Physical T M x (fun s _ => exp (u*(logSize T)^(0.5:ℝ)) ≤ s.card)
        (exp (4*κ*(logSize T)^(0.5:ℝ))) G := by
  obtain ⟨J',hJ'⟩ := h.tests _ h.window_short i
  refine ⟨applyWeight F (l.weight hd (rounds T) b p i J'),?_,?_⟩
  · let X := exp (-c*(logSize T)^(0.384:ℝ))
    have hx : 0 ≤ X := (Real.exp_pos _).le
    have hw := l.weight_shorten h.poly h.stable h.heights.active hJ.active hJ'.active
    have h₁ : 0 ≤ (l.k:ℝ) * shortFactor l (rounds T) V (logSize T) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) (l.leakage_pos _).le)
          hJ.active.pos) hJ'.active.pos)
    have h₂ : (l.k:ℝ) * shortFactor l (rounds T) V (logSize T) * D ≤ C*X := by
      rw [mul_right_comm]
      refine le_trans (mul_le_mul_of_nonneg_left
        (h.decay.short_bound (Nat.le_ceil _) h.logs)
        (mul_nonneg (Nat.cast_nonneg l.k) h.fixed.positive.le)) ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.fixed.total.trans hC) hx
    rw [mul_right_comm C _ (exp _)]
    exact base.energy.difference_le h₁ h.fixed.positive h.modulus h.large h.pos hw h₂
  · refine (h.direct base hJ' le_rfl).weaken ?_ le_rfl
    intro s a _ hs
    have hp := zero_le_one.trans h.logs
    have ha := (l.good.pos.trans_le (alpha_bounds l.good.pos i).1).le
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left ha) (by positivity))) hs

end Profile
end Quartic5.Fejer

end
end

section

/-! Small-prime removal uses the extracted quadratic factor for the shortest
windows and the random translations for longer ones. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Supply Quartic5.Field
open Desieve (leak degree rounds near)
open Real (exp)

variable {T : ℕ} {M : Level} {N E R : ℕ} [NeZero N] {x : O}
  {η ζ u δ κ V c D K₀ K B C ε H₀ H A : ℝ} {l : Layers u δ}
  {F : Grid N → ℂ} {b p f J : Freq N → ℝ}
  {hd : Supply.level N ≤ M} {i : Index u} [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)]

namespace Profile

variable (h : Profile l hd T η K₀ D B K ε H₀ κ V c b p f)
  (base : BasisData R T M E x ζ K₀ D F b)

include h base

theorem small_window (hC : K₀*E ≤ C)
    (hm : degree A ≤ rounds T) (i : Index u) :
    Physical T M x (Packet.RegularFibre R T ζ K C)
      (K*rate M T*exp (Desieve.work K A)) (applyWeight F (l.weight hd (degree A) b p i 1)) := by
  let w : Freq N → ℂ := fun ξ => (center hd (l.base (degree A) b p i) ξ:ℂ)
  let Z : Freq N → ℂ := (fun ξ => (b ξ:ℂ)) * wave F
  have he : applyWeight F (l.weight hd (degree A) b p i 1) = synth (w*Z) := by
    rw [l.projected_one h.stable,applyWeight]
    congr 1
    funext ξ
    simp only [w,Z,Pi.mul_apply,Complex.ofReal_mul]
    ring
  have ht : Tame M ((T:ℝ)/2) (exp (Desieve.work K A)) w :=
    (l.projected_tame hd h.poly (degree A) i).mono (h.fixed.side h.heights hm)
      (Real.exp_le_exp.mpr (h.fixed.costs _))
  have hs : ∀ v : Grid N, tiny M ((T:ℝ)/2) v →
      Physical T M x (Packet.RegularFibre R T ζ K₀ (K₀*E)) (D*rate M T)
        (fun y => synth Z (y-v)) := base.slide
  rw [he]
  refine (Band.tame_physical h.modulus ht hs).weaken ?_ ?_
  · intro A a _ hq
    exact Desieve.fibre_mono hq h.large h.fixed.fibre hC
  rw [mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.fixed.dense
    (rate_pos h.modulus h.large).le) (Real.exp_pos _).le

theorem large_window (hm : degree A ≤ rounds T) (hA : 0 ≤ A)
    (hJ : Captured M (extent T η) (Desieve.height A) (alpha i+u) κ u V f J) :
    Physical T M x (fun s _ => exp (u * Desieve.height A) ≤ s.card)
      (K*exp (Desieve.work K A + 2*κ*Desieve.height A))
      (applyWeight F (l.weight hd (degree A) b p i J)) := by
  have hX : 2*(κ*Desieve.height A)+l.cost B (degree A) ≤
      Desieve.work K A + 2*κ*Desieve.height A := by
    rw [←mul_assoc,add_comm]
    exact add_le_add (h.fixed.costs _) le_rfl
  have hw := l.scaled h.poly h.stable hJ _ (h.fixed.radius h.heights hm) hX
  refine (base.spread hw).weaken ?_ (le_mul_of_one_le_left (Real.exp_pos _).le h.fixed.one)
  intro s a _ hs
  have ha := (l.good.pos.trans_le (alpha_bounds l.good.pos i).1).le
  exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
    (by unfold Desieve.height; positivity))) hs

omit [DecidableEq (Residue.Ring M)] in
theorem swap (hA : 0 ≤ A) (hm : 0 < degree A) (hn : degree A ≤ rounds T)
    (hJ : Captured M (extent T η) (logSize T) (alpha i+u) κ u V f J)
    {J' : Freq N → ℝ} (hJ' : Active i (during u V A (logSize T)) f J') :
    ∑ y, ‖applyWeight F (l.weight hd (rounds T) b p i J) y-
      applyWeight F (l.weight hd (degree A) b p i J') y‖^2 ≤
      share M T * (K * rate M T * leak A (logSize T) c)^2 := by
  have hx := Desieve.leak_nonneg A (logSize T) c
  have hw := l.weight_replace h.poly h.stable hm hn hJ.active hJ'
  have h₁ : 0 ≤ (l.k:ℝ) * swapFactor l (rounds T) V A (logSize T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (l.leakage_pos _).le)
        hJ.active.pos) hJ'.pos) (Layers.switchLoss_nonneg l.good.pos _))
  have h₂ : (l.k:ℝ) * swapFactor l (rounds T) V A (logSize T) * D ≤ K*leak A (logSize T) c := by
    rw [mul_right_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (h.decay.swap_bound (Nat.le_ceil _) h.logs hA)
      (mul_nonneg (Nat.cast_nonneg l.k) h.fixed.positive.le)) ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h.fixed.total hx
  rw [mul_right_comm K _ (leak _ _ _)]
  exact base.energy.difference_le h₁ h.fixed.positive h.modulus h.large h.pos hw h₂

theorem cover (hC : K₀*E ≤ C)
    (hJ : Captured M (extent T η) (logSize T) (alpha i+u) κ u V f J) :
    Desieve.Wave R T M x ζ u K c C κ (applyWeight F (l.weight hd (rounds T) b p i J)) := by
  refine ⟨h.weight_energy base i hJ.range,?_⟩
  intro A _ hL hreg
  have ha : 200 ≤ A := hreg.1
  have ha₀ : 0 ≤ A := by linarith
  obtain ⟨hm,hn,_⟩ := h.heights.short A ha hL
  by_cases he : near A (logSize T)
  · have ht : Active i (during u V A (logSize T)) f 1 := by
      rw [during,ite_eq_left he]
      exact Active.trivial i f
    refine ⟨_,h.swap base ha₀ hm hn hJ ht,?_⟩
    rw [ite_eq_left he]
    exact h.small_window base hC hn i
  obtain ⟨J',hw⟩ := h.tests _ (h.window_far ha hL he) i
  have ht : Active i (during u V A (logSize T)) f J' := by
    rw [during,ite_eq_right he]
    exact hw.active
  refine ⟨_,h.swap base ha₀ hm hn hJ ht,?_⟩
  rw [ite_eq_right he]
  exact h.large_window base hn ha₀ hw

theorem piece (hC : K ≤ C) (hC' : K₀*E ≤ C)
    (hJ : Captured M (extent T η) (logSize T) (alpha i+u) κ u V f J) :
    SievePair.Piece R T M x ζ u K c C κ (alpha i)
      (applyWeight F (l.weight hd (rounds T) b p i J)) :=
  ⟨h.direct base hJ h.heights.Hle,h.shortened base hC hJ,h.cover base hC' hJ⟩

end Profile
end Quartic5.Fejer

end
end

section

/-! Returning from the centered experiment to the frequency weight on the prime sample. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Quartic5.Fejer.Layers

open Edge Supply

variable {M : Level} {N T E n : ℕ} [NeZero N] {a η δ r B u d t : ℝ}
    {b p f : Freq N → ℝ} {J : Index u → Freq N → ℝ}

theorem raw_gain_clipped (l : Layers u δ) (h : PolynomialInput r B u b p f)
    (hn : 0 < n) (hJ : ∀ i, Active i d f (J i))
    (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (ξ : Freq N) (hg : δ^2/4 ≤ b ξ) :
    min 1 (f ξ) - 13*u ≤ ∑ i, alpha i * l.raw n b p i (J i) ξ := by
  let g (ζ : Freq N) := min 1 (f ζ)
  have h' : PolynomialInput r B u b p g := by
    refine ⟨h.radius, h.budget, h.amplitude, h.bound, h.level, h.range, ?_⟩
    intro ζ
    unfold g
    rcases le_total (f ζ) 1 with ht|ht
    · rw [min_eq_right ht]
      exact h.accuracy ζ
    rw [min_eq_left ht, abs_of_nonpos (sub_nonpos.mpr (h.range ζ).2)]
    linarith only [ht, (abs_le.mp (h.accuracy ζ)).1]
  have hJ' : ∀ i, Active i d g (J i) :=
    fun i => ⟨(hJ i).range, (hJ i).pos,
      fun ζ hζ => (hJ i).upper ζ (hζ.trans (min_le_right _ _))⟩
  exact l.raw_gain h' hn hJ' he ξ (min_le_left _ _) hg

lemma on_gate {v : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hu : 2000*u ≤ a*δ) (hη : 1000*η ≤ a) (hv : δ/2 ≤ v) (hv' : v ≤ 1) :
    (1-a/50)*v ≤ min 1 ((1-5*η)*v) - 13*u := by
  have hv0 : 0 ≤ v := by linarith only [hv,hδ]
  have hp := mul_nonneg ha.le hv0
  have h13 : 13*u ≤ (13*a/1000)*v := by
    linarith only [hu, mul_le_mul_of_nonneg_left hv ha.le, hp]
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [h13, hv', hp])
    (by linarith only [h13, hp, mul_le_mul_of_nonneg_right hη hv0])

variable [NeZero E] [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)]
    {z : Quad} {c : (Orders.Label E → ℂ) → ℝ}

lemma in_range (hc : Shape c) (ξ : Freq N) : rated t η δ z E T c ξ ∈ Set.Icc (0:ℝ) 1 := by
  rw [rated,indicator]
  have h := le_min zero_le_one (hc.nonneg
    (Cell.adjusted z (poolLabel (Orders.labelMap E)) (pool3 t η T) ξ))
  exact ⟨mul_nonneg (Cell.gate_nonneg _ _) h,
    (mul_le_of_le_one_left h (Cell.gate_le _ _)).trans (min_le_left _ _)⟩

theorem lifted_raw_bound (l : Layers u δ) (ha : 0 < a)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 2000*u ≤ a*δ) (hη : 1000*η ≤ a)
    (hn : 0 < n) (hc : Shape c)
    (h : PolynomialInput r B u (Packet.score t η T E z) p
      (fun ξ => discounted η (fun b => lift (min 1 (c b)))
        (Cell.adjusted z (poolLabel (Orders.labelMap E)) (pool3 t η T) ξ)))
    (hJ : ∀ i, Active i d
      (fun ξ => discounted η (fun b => lift (min 1 (c b)))
        (Cell.adjusted z (poolLabel (Orders.labelMap E)) (pool3 t η T) ξ))
      (J i))
    (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (ξ : Freq N) :
    (1-a/50)*lift (rated t η δ z E T c ξ) ≤
      ∑ i, alpha i * l.raw n (Packet.score t η T E z) p i (J i) ξ := by
  let y := Cell.adjusted z (poolLabel (Orders.labelMap E)) (pool3 t η T) ξ
  change (1-a/50)*lift (Cell.gate δ y * min 1 (c y)) ≤ _
  rw [Cell.gate]
  split
  · rename_i hgate
    rw [one_mul]
    have hv : δ/2 ≤ min 1 (c y) := le_min (by linarith only [hδ'])
      ((div_le_div_of_nonneg_right hgate (by norm_num : (0:ℝ) ≤ 2)).trans (hc.major y))
    have h₀ : 0 ≤ min 1 (c y) := le_min zero_le_one (hc.nonneg _)
    have h₁ := lift_le_one h₀ (min_le_left _ _)
    have hscore : δ^2/4 ≤ Packet.score t η T E z ξ := by
      change δ^2/4 ≤ Cell.rms y ^ 2 / 4
      gcongr
    have hl := l.raw_gain_clipped h hn hJ he ξ hscore
    change min 1 ((1-5*η)*min 1 (lift (min 1 (c y)))) - 13*u ≤ _ at hl
    rw [min_eq_right h₁] at hl
    exact (on_gate ha hδ hu hη (hv.trans (le_lift h₀)) h₁).trans hl
  rw [zero_mul,show lift 0 = 0 by simp [lift], mul_zero]
  exact l.raw_pos h n hJ ξ

theorem rated_bound (l : Layers u δ) (ha : 0 < a) (ha' : a ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 2000*u ≤ a*δ) (hη : 1000*η ≤ a)
    (hn : 0 < n) (hd : Supply.level N ≤ M) (hN : 32*T < N) (x : Residue.Ring M) (hc : Shape c)
    (h : PolynomialInput r B u (Packet.score t η T E z) p
      (fun ξ => discounted η (fun b => lift (min 1 (c b)))
        (Cell.adjusted z (poolLabel (Orders.labelMap E)) (pool3 t η T) ξ)))
    (hJ : ∀ i, Active i d
      (fun ξ => discounted η (fun b => lift (min 1 (c b)))
        (Cell.adjusted z (poolLabel (Orders.labelMap E)) (pool3 t η T) ξ))
      (J i))
    (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (hg : gain (Packet.single N M T x) alpha
      (fun i => l.weight hd n (Packet.score t η T E z) p i (J i)) ≤
        (2+a/4)*budget M T) (hb : 0 ≤ budget M T) :
    Balance.charge (rated t η δ z E T c)
      (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x)) ≤ (2+a)*budget M T := by
  have hp (ξ : Freq N) : (1-a/50)*rated t η δ z E T c ξ ≤
      ∑ i, alpha i * l.raw n (Packet.score t η T E z) p i (J i) ξ :=
    (mul_le_mul_of_nonneg_left (le_lift (in_range hc ξ).1)
      (by linarith only [ha'] : 0 ≤ 1-a/50)).trans
        (l.lifted_raw_bound ha hδ hδ' hu hη hn hc h hJ he ξ)
  apply le_of_mul_le_mul_left _ (show 0 < 1-a/50 by linarith only [ha'])
  refine le_trans (le_trans ?_ hg) ?_
  · rw [gain]
    simp_rw [Packet.single_wave hN x]
    change _ ≤ Balance.charge (fun ξ => ∑ i, alpha i *
        l.weight hd n (Packet.score t η T E z) p i (J i) ξ)
      (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x))
    rw [l.center_gain]
    simp only [Balance.charge, mul_expect, ← mul_assoc]
    exact expect_le_expect fun ξ _ => mul_le_mul_of_nonneg_right (hp ξ) (sq_nonneg _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [ha, mul_le_mul_of_nonneg_left ha' ha.le]) hb

end Quartic5.Fejer.Layers

end
end
