import Mathlib
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FourierTools
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ActualPairs
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoxControl
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MarkTheory
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.OrderSummation
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MarkedBound
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoxAnchor
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalDensity
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ChannelTest
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ProjectScreen
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Scalar inequalities used twice in the endpoint argument. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Quartic5.Extreme

variable {a τ r m w : ℝ}

/-- Cost of deleting the layers below the endpoint. -/
def loss (τ : ℝ) : ℝ := 200000 / τ^4

lemma loss_nonneg (τ : ℝ) : 0 ≤ loss τ := by unfold loss; positivity

structure Tiny (a τ : ℝ) : Prop where
  apos : 0 < a
  pos : 0 < τ
  small : τ ≤ 1/10000
  budget : 100*a ≤ 1/100000000 * τ^6

namespace Tiny

variable (h : Tiny a τ)
include h

lemma le_one : τ ≤ 1 := by linarith only [h.small]

lemma square : 100*a ≤ τ^2 := by
  have hu : τ^6 ≤ τ^2 := pow_le_pow_of_le_one h.pos.le h.le_one (by decide)
  linarith only [h.budget,hu,sq_nonneg τ]

lemma linear : 100*a ≤ τ := by
  exact h.square.trans (by nlinarith only [h.pos,h.le_one])

lemma small_a : a ≤ 1/1000 := by linarith only [h.linear,h.small]

lemma scaled_loss : loss τ * (103*a) ≤ τ/4 := by
  unfold loss
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos h.pos 4)]
  have hu : τ^6 ≤ τ^5 := pow_le_pow_of_le_one h.pos.le h.le_one (by decide)
  linarith only [h.budget,hu,pow_pos h.pos 5]

lemma top_mass
    (hm : (1-a)*(r+1/100000*r*(1-r)^2) ≤ m)
    (hw : m ≤ 1-τ+τ*w)
    (hr : 1-τ^2 ≤ r) :
    1-2*τ ≤ w := by
  have hu : 0 ≤ 1-a := by linarith only [h.small_a]
  have hs : 0 ≤ r := (sub_nonneg.mpr (by nlinarith only [h.le_one,h.pos])).trans hr
  have h₁ := mul_le_mul_of_nonneg_left
    (hr.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1/100000*r*(1-r)^2))) hu
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [h₁.trans (hm.trans hw),h.square,h.apos,
    mul_nonneg h.apos.le (sq_nonneg τ)]

/-- The pointwise bound integrates against an arbitrary nonnegative test. -/
lemma retain (hr : r ∈ Set.Icc (0:ℝ) 1) (hw₀ : 0 ≤ w)
    (hm : (1-a)*(r+1/100000*r*(1-r)^2) ≤ m)
    (hw : m ≤ 1-τ+τ*w) :
    (1-3*τ)*r ≤ (1-τ)*w + loss τ * (m - (1-a)*r) := by
  have hu : 1/2 ≤ 1-a := by linarith only [h.small_a]
  have hτ : 0 ≤ 1-τ := sub_nonneg.mpr h.le_one
  have hr₀ := hr.1
  have ha : 1/200000*r*(1-r)^2 ≤ m - (1-a)*r := by
    have h₁ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/100000*r*(1-r)^2)
    linarith only [hm,h₁]
  rcases le_total (1-τ^2) r with h₀|h₀
  · have hdiff := mul_nonneg (loss_nonneg τ)
      (le_trans (by positivity : 0 ≤ 1/200000*r*(1-r)^2) ha)
    refine le_trans ?_ (le_add_of_nonneg_right hdiff)
    have hr' := mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ 1-3*τ by linarith only [h.small])
    linarith only [hr',mul_le_mul_of_nonneg_left (h.top_mass hm hw h₀) hτ,sq_nonneg τ]
  have hpow : τ^4 ≤ (1-r)^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith only [h₀]) _
  have h₁ := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 1/200000*r)
  refine (show (1-3*τ)*r ≤ r by linarith only [mul_nonneg h.pos.le hr₀]).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hτ hw₀))
  unfold loss
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h.pos 4)]
  linarith only [h₁.trans ha]

lemma retained {I I' H B : ℝ} (hB : 0 ≤ B)
    (hr : (1-3*τ)*H ≤ I' + loss τ * (I - (1-a)*H))
    (hi : I ≤ (2+a)*B) (hh : (2-100*a)*B ≤ H) :
    (2-7*τ)*B ≤ I' := by
  have hm : (2+a) - (1-a)*(2-100*a) ≤ 103*a := by nlinarith only [sq_nonneg a]
  have hd : I - (1-a)*H ≤ (103*a)*B := by
    have hu : 0 ≤ 1-a := by linarith only [h.small_a]
    linarith only [hi,mul_le_mul_of_nonneg_left hh hu,mul_le_mul_of_nonneg_right hm hB]
  have h₁ : loss τ * (I - (1-a)*H) ≤ (τ/4)*B := by
    refine (mul_le_mul_of_nonneg_left hd (loss_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.scaled_loss hB
  have he : 2-7*τ+τ/4 ≤ (1-3*τ)*(2-100*a) := by
    have hu : τ^2 ≤ τ/4 := by nlinarith only [h.pos,h.small]
    linarith only [hu,h.square,h.pos,mul_nonneg h.apos.le h.pos.le]
  linarith only [hr,h₁,mul_le_mul_of_nonneg_right he hB,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-3*τ by linarith only [h.small])]

lemma defect {I : ℝ} (hi : 2-7*τ ≤ I) (hu : I ≤ 2+a) :
    (2+a)*I + a - 4*I + 4*(1+a) ≤ 15*τ := by
  have hx := mul_le_mul_of_nonneg_left hu h.apos.le
  have hy : a^2 ≤ a := by nlinarith only [h.apos,h.small_a]
  linarith only [hx,hy,hi,h.linear,h.apos]

end Tiny

variable {ι : Type*} [Fintype ι]

def selected (τ : ℝ) (v : ι → ℝ) : Finset ι := univ.filter fun i => 1-τ ≤ v i

lemma selected_le {v w : ι → ℝ} (hv : ∀ i, v i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 1)
    (hτ : τ ≤ 1) :
    ∑ i, v i * w i ≤ 1 - τ + τ * ∑ i ∈ selected τ v, w i := by
  have h : ∑ i, v i * w i ≤ ∑ i, ((1-τ)*w i + τ*(if 1-τ ≤ v i then w i else 0)) := by
    refine sum_le_sum fun i _ => ?_
    split
    · linarith only [mul_le_mul_of_nonneg_right (hv i) (hw i)]
    · rename_i hh
      simpa only [mul_zero,add_zero] using mul_le_mul_of_nonneg_right (le_of_not_ge hh) (hw i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at h
  have hu : (1-τ) * ∑ i, w i ≤ 1-τ := mul_le_of_le_one_right (sub_nonneg.mpr hτ) ht
  exact h.trans (add_le_add_left hu _)

lemma selected_lower {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i, 0 ≤ w i) (τ : ℝ) :
    (1-τ)*(∑ i ∈ selected τ v, w i) ≤ ∑ i, v i * w i := by
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ selected τ v, v i * w i)
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (hw i)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hv i) (hw i)


/-- Endpoint energy after all nonselected labels have been discarded. -/
theorem retained_expect {Γ : Type*} [Fintype Γ] (h : Tiny a τ)
    (r m w f : Γ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ ξ, 0 ≤ f ξ) (hr : ∀ ξ, r ξ ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ ξ, 0 ≤ w ξ)
    (hm : ∀ ξ, (1-a)*(r ξ+1/100000*r ξ*(1-r ξ)^2) ≤ m ξ)
    (hc : ∀ ξ, m ξ ≤ 1-τ+τ*w ξ)
    (hu : (𝔼 ξ, m ξ*f ξ) ≤ (2+a)*B)
    (hl : (2-100*a)*B ≤ (𝔼 ξ, r ξ*f ξ)) :
    (2-7*τ)*B ≤ 𝔼 ξ, (1-τ)*w ξ*f ξ := by
  refine h.retained hB ?_ hu hl
  simp only [mul_expect,← expect_sub_distrib,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  convert mul_le_mul_of_nonneg_right (h.retain (hr ξ) (hw ξ) (hm ξ) (hc ξ)) (hf ξ)
    using 1 <;> ring

theorem Tiny.defect_scaled (h : Tiny a τ) {I p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (hi : (2-7*τ)*B ≤ I) (hu : I ≤ (2+a)*B) :
    (2+a)*p*I + a*p*B - 4*p*I + 4*(1+a)*p*B ≤ 15*τ*p*B := by
  have hh := h.defect ((le_div_iff₀ hB).mpr hi) ((div_le_iff₀ hB).mpr hu)
  have hu' := mul_le_mul_of_nonneg_right hh (mul_pos hp hB).le
  convert hu' using 1 <;> field_simp

end Quartic5.Extreme

end
end

section

/-! Extract the physical deficit on a disjoint product test from the second comparison. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace Quartic5.Extreme

variable {p ρ σ v a τ C I s : ℝ} {F S A : ℂ}

lemma norm_sub (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 - 2*(x*conj y).re + ‖y‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def slack (p ρ σ v : ℝ) (A F : ℂ) : ℝ :=
  ρ*(σ*‖(v:ℂ)*A‖^2) - 4*p*(A*conj F).re + 4*p^2*‖F‖^2

lemma slack_nonneg (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hs : F ≠ 0 → σ = ρ⁻¹ ∧ v = 1) :
    0 ≤ slack p ρ σ v A F := by
  by_cases hz : F = 0
  · simp only [slack,hz,map_zero,mul_zero,Complex.zero_re,sub_zero,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    positivity
  obtain ⟨rfl,rfl⟩ := hs hz
  have he : slack p ρ (ρ⁻¹) 1 A F = ‖A - ((2*p:ℝ):ℂ)*F‖^2 := by
    rw [slack,norm_sub,mul_inv_cancel_left₀ hρ.ne']
    simp only [Complex.ofReal_one,one_mul,← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]; exact sq_nonneg _

lemma product_point (hp : 0 < p) (hs : 0 < s) (hC : 0 < C)
    (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hF : F ≠ 0 → σ = ρ⁻¹ ∧ v = 1)
    (hS : S ≠ 0 → F = 0 ∧ σ = ρ⁻¹ ∧ 1/2 ≤ v)
    (hb : ‖S‖ ≤ C/(p*s)) :
    ‖S‖ * ‖(↑(p⁻¹):ℂ) * A‖^2 ≤ (4*C/(p^3*s)) * slack p ρ σ v A F := by
  by_cases hz : S = 0
  · rw [hz,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) (slack_nonneg hρ hσ hF)
  obtain ⟨rfl,rfl,hv⟩ := hS hz
  have hv' : 1 ≤ 4*v^2 := by nlinarith
  have hv₀ : 0 ≤ v := by linarith
  have he : slack p ρ (ρ⁻¹) v A 0 = v^2*‖A‖^2 := by
    rw [slack,mul_inv_cancel_left₀ hρ.ne',norm_mul,Complex.norm_real,Real.norm_of_nonneg hv₀,
      mul_pow]
    simp
  rw [he, norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ p⁻¹)]
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  have hx := mul_le_mul_of_nonneg_right hv' (sq_nonneg ‖A‖)
  field_simp
  nlinarith only [hx]

variable {Γ : Type*} [Fintype Γ]

theorem Tiny.product_test (h : Tiny a τ) (hp : 0 < p) (hs : 0 < s) (hC : 0 < C)
    (hρ : 0 < ρ) (σ v : Γ → ℝ) (A F S : Γ → ℂ)
    (hσ : ∀ y, 0 ≤ σ y)
    (hF : ∀ y, F y ≠ 0 → σ y = ρ⁻¹ ∧ v y = 1)
    (hS : ∀ y, S y ≠ 0 → F y = 0 ∧ σ y = ρ⁻¹ ∧ 1/2 ≤ v y)
    (hb : ∀ y, ‖S y‖ ≤ C/(p*s))
    (hmass : (∑ y, ‖F y‖^2) ≤ (1+a)*s*p)
    (hpair : (∑ y, A y * conj (F y)) = (I:ℂ))
    (hcomp : ρ*(∑ y, σ y*‖(v y:ℂ)*A y‖^2) ≤ (2+a)*p*I + a*p*(p^2*s))
    (hi : (2-7*τ)*(p^2*s) ≤ I) (hu : I ≤ (2+a)*(p^2*s)) :
    (∑ y, ‖S y‖ * ‖(↑(p⁻¹):ℂ)*A y‖^2) ≤ 60*C*τ := by
  have hdef : (∑ y, slack p ρ (σ y) (v y) (A y) (F y)) ≤ 15*τ*p*(p^2*s) := by
    simp only [slack,sum_add_distrib,sum_sub_distrib,← mul_sum,← Complex.re_sum,hpair,
      Complex.ofReal_re]
    have hbig := h.defect_scaled hp (by positivity) hi hu
    linarith only [hbig,hcomp,mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 4*p^2)]
  calc
    _ ≤ ∑ y, (4*C/(p^3*s)) * slack p ρ (σ y) (v y) (A y) (F y) :=
      sum_le_sum fun y _ => product_point hp hs hC hρ (hσ y) (hF y) (hS y) (hb y)
    _ ≤ 4*C/(p^3*s) * (15*τ*p*(p^2*s)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hdef (by positivity)
    _ = _ := by field_simp; ring

end Quartic5.Extreme

end
end

section

/-! Projection onto the retained layers. All retained labels use one common fee. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace Quartic5.Extreme

open Fejer

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι]
  {τ a p s : ℝ} {α : ι → ℝ} {φ : ι → AddChar Γ ℂ → ℝ}

abbrev High (τ : ℝ) (α : ι → ℝ) := ↥(selected τ α)

def topLayer (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ)
    (i : High τ α) := φ i.val

def mask (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) (ξ : AddChar Γ ℂ) :=
  ∑ i ∈ selected τ α, φ i ξ

def amount (F : Γ → ℂ) (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) :=
  gain F (fun _ : High τ α => 1-τ) (topLayer τ α φ)

def retainedWave (F : Γ → ℂ) (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ)
    (y : Γ) :=
  ∑ i : High τ α, ((1-τ:ℝ):ℂ) * piece F (topLayer τ α φ) i y

def signal (F : Γ → ℂ) (p τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ)
    (y : Γ) :=
  (↑(p⁻¹):ℂ) * retainedWave F τ α φ y

omit [Fintype Γ] in
lemma mask_eq (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) (ξ : AddChar Γ ℂ) :
    mask τ α φ ξ = ∑ i : High τ α, topLayer τ α φ i ξ := by
  exact (Finset.sum_coe_sort (selected τ α) (fun i => φ i ξ)).symm

lemma amount_eq (F : Γ → ℂ) (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) :
    amount F τ α φ = 𝔼 ξ, (1-τ)*mask τ α φ ξ * ‖wave F ξ‖^2 := by
  simp only [amount,gain,mask_eq,mul_sum]

lemma retained_pair (F : Γ → ℂ) (τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) :
    (∑ y, retainedWave F τ α φ y * conj (F y)) = (amount F τ α φ : ℂ) :=
  gain_inner F (fun _ : High τ α => 1-τ) (topLayer τ α φ)

lemma signal_wave (F : Γ → ℂ) (p τ : ℝ) (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ)
    (ξ : AddChar Γ ℂ) :
    wave (signal F p τ α φ) ξ = (↑((1-τ)*mask τ α φ ξ/p):ℂ) * wave F ξ := by
  have hf := wave_mixed F (fun _ : High τ α => 1-τ) (topLayer τ α φ)
    (fun _ => (↑(p⁻¹):ℂ)) ξ
  have he : signal F p τ α φ =
      fun x => ∑ i : High τ α, (↑(p⁻¹):ℂ) * ((1-τ:ℝ):ℂ) * piece F (topLayer τ α φ) i x := by
    funext x
    simp only [signal,retainedWave,mul_sum,mul_assoc]
  rw [he,hf,mask_eq,← sum_mul]
  push_cast
  ring

structure Gate (α : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) : Prop where
  fees : ∀ i, α i ∈ Set.Icc (0:ℝ) 1
  nonneg : ∀ i ξ, 0 ≤ φ i ξ
  total : ∀ ξ, ∑ i, φ i ξ ≤ 1

namespace Gate
variable (h : Gate α φ)
include h

omit [Fintype Γ] in
lemma mask_bounds (τ : ℝ) (ξ : AddChar Γ ℂ) :
    mask τ α φ ξ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => h.nonneg i _,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h.nonneg i _).trans (h.total ξ)⟩

omit [Fintype Γ] in
lemma top_total (τ : ℝ) (ξ : AddChar Γ ℂ) :
    ∑ i : High τ α, topLayer τ α φ i ξ ≤ 1 := by
  rw [← mask_eq]
  exact (h.mask_bounds τ ξ).2

omit [Fintype Γ] in
lemma value_upper (ht : τ ≤ 1) (ξ : AddChar Γ ℂ) :
    ∑ i, α i * φ i ξ ≤ 1-τ+τ*mask τ α φ ξ :=
  selected_le (fun i => (h.fees i).2) (fun i => h.nonneg i ξ) (h.total ξ) ht

lemma amount_le (F : Γ → ℂ) (τ : ℝ) : amount F τ α φ ≤ gain F α φ := by
  rw [amount_eq,gain]
  exact expect_le_expect fun ξ _ =>
    mul_le_mul_of_nonneg_right
      (selected_lower (fun i => (h.fees i).1) (fun i => h.nonneg i ξ) τ) (sq_nonneg _)

lemma amount_ge (ht : Tiny a τ) (F : Γ → ℂ) (r : AddChar Γ ℂ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hr : ∀ ξ, r ξ ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ ξ, (1-a)*(r ξ+1/100000*r ξ*(1-r ξ)^2) ≤ ∑ i, α i*φ i ξ)
    (hu : gain F α φ ≤ (2+a)*B)
    (hl : (2-100*a)*B ≤ 𝔼 ξ, r ξ*‖wave F ξ‖^2) :
    (2-7*τ)*B ≤ amount F τ α φ := by
  rw [amount_eq]
  exact retained_expect ht r _ (mask τ α φ) _ hB (fun _ => sq_nonneg _) hr
    (fun ξ => (h.mask_bounds τ ξ).1) hm (h.value_upper ht.le_one) hu hl

omit [Fintype Γ] in
lemma scalar_range (ht : Tiny a τ) (ξ : AddChar Γ ℂ) :
    (1-τ)*mask τ α φ ξ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr ht.le_one) (h.mask_bounds _ ξ).1,
    (mul_le_of_le_one_left (h.mask_bounds _ ξ).1 (sub_le_self _ ht.pos.le)).trans
      (h.mask_bounds _ ξ).2⟩

lemma signal_norm (ht : Tiny a τ) (hp : 0 < p) (F : Γ → ℂ)
    (hu : gain F α φ ≤ (2+a)*(p^2*s)) :
    (𝔼 ξ, ‖wave (signal F p τ α φ) ξ‖^2) ≤ (2+a)*s := by
  have hpu := (h.amount_le F τ).trans hu
  rw [amount_eq] at hpu
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_expect]
  refine (expect_le_expect fun ξ _ => ?_).trans (hpu.trans_eq (by ring))
  rw [signal_wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,div_pow]
  generalize hx : (1-τ)*mask τ α φ ξ = x
  obtain ⟨hx₀,hx₁⟩ := hx ▸ h.scalar_range ht ξ
  have hx' : x^2 ≤ x := by nlinarith only [hx₀,hx₁]
  calc
    _ = x^2*‖wave F ξ‖^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hx' (sq_nonneg _)

lemma signal_small (ht : Tiny a τ) (hp : 0 < p) (F : Γ → ℂ)
    {ξ : AddChar Γ ℂ} {b : ℝ} (hb : mask τ α φ ξ ≤ b) :
    ‖wave (signal F p τ α φ) ξ‖ ≤ b * ‖wave F ξ‖ / p := by
  rw [signal_wave,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (h.scalar_range ht ξ).1 hp.le),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (h.mask_bounds _ ξ).1 (sub_le_self _ ht.pos.le)).trans hb)
    (norm_nonneg _)) hp.le

end Gate
end Quartic5.Extreme

end
end

section

/-! Correlation of the retained signal with the box. The error term on the
complement of the central set is charged at the scale of the square of the rate. -/
open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Extreme

variable {a p τ w s : ℝ}

private lemma mixed_point {Z : Prop} [Decidable Z] (ht : Tiny a τ)
    (hp : 0 < p) (hw : w ∈ Set.Icc (0:ℝ) 1) (hZ : Z → 1-3*τ ≤ w)
    (U J : ℂ) :
    (U * conj J).re - p * (((↑(w/p):ℂ)*U) * conj J).re ≤
      (8/5*τ/p)*(w*‖U‖^2) + 3/2*τ*p*‖J‖^2 + τ/4*‖U‖^2 +
        τ⁻¹*(if Z then (0:ℝ) else ‖J‖^2) := by
  have hτ := ht.pos
  have hw₀ := hw.1
  have hr := Complex.re_le_norm (U * conj J)
  rw [norm_mul,Complex.norm_conj] at hr
  have he : (U * conj J).re - p * (((↑(w/p):ℂ)*U) * conj J).re =
      (1-w) * (U*conj J).re := by
    rw [mul_assoc,Complex.re_ofReal_mul]
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hw.2)).trans ?_
  split
  · rename_i hz
    have hn : 3/2 ≤ 8/5*w := by linarith only [hZ hz,ht.small]
    refine (mul_le_mul_of_nonneg_right (show 1-w ≤ 3*τ by linarith only [hZ hz])
      (by positivity : 0 ≤ ‖U‖*‖J‖)).trans ?_
    rw [mul_zero,add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ τ/4*‖U‖^2))
    apply le_of_mul_le_mul_left _ hp
    field_simp
    nlinarith only [sq_nonneg (‖U‖ - p*‖J‖),mul_le_mul_of_nonneg_right hn (sq_nonneg ‖U‖)]
  · refine (mul_le_of_le_one_left (by positivity : 0 ≤ ‖U‖*‖J‖)
      (sub_le_self _ hw₀)).trans ?_
    rw [add_assoc _ (τ/4*‖U‖^2)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    field_simp
    nlinarith only [sq_nonneg (τ*‖U‖-2*‖J‖)]

variable {Δ : Type*} [Fintype Δ]

lemma mixed_average (ht : Tiny a τ) (hp : 0 < p) (hp' : p ≤ 1/10) (hs : 0 < s)
    (Z : Finset Δ) (U J : Δ → ℂ) (w : Δ → ℝ)
    (hw : ∀ ξ, w ξ ∈ Set.Icc (0:ℝ) 1) (hZ : ∀ ξ ∈ Z, 1-3*τ ≤ w ξ)
    (hmain : (1-τ/2)*s*p ≤ (𝔼 ξ, U ξ * conj (J ξ)).re)
    (hU : (𝔼 ξ, ‖U ξ‖^2) ≤ (1+a)*s*p)
    (hJ : (𝔼 ξ, ‖J ξ‖^2) ≤ (1+τ)*s)
    (hA : (𝔼 ξ, w ξ*‖U ξ‖^2) ≤ (2+a)*(p^2*s))
    (hO : (𝔼 ξ, if ξ ∈ Z then (0:ℝ) else ‖J ξ‖^2) ≤ τ^2*p^2*s) :
    (1-6*τ)*s ≤ (𝔼 ξ, ((↑(w ξ/p):ℂ)*U ξ) * conj (J ξ)).re := by
  have hτ := ht.pos
  have hb := expect_le_expect (s := univ) (fun ξ _ =>
    mixed_point (Z := ξ ∈ Z) ht hp (hw ξ) (hZ ξ) (U ξ) (J ξ))
  rw [expect_sub_distrib,← mul_expect,← Complex.re_expect,← Complex.re_expect] at hb
  simp only [expect_add_distrib,← mul_expect] at hb
  have h₁ := mul_le_mul_of_nonneg_left hA (show 0 ≤ 8/5*τ/p by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 3/2*τ*p by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hU (show 0 ≤ τ/4 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hO (show 0 ≤ τ⁻¹ by positivity)
  have hc : 8/5*τ/p*((2+a)*(p^2*s)) + 3/2*τ*p*((1+τ)*s) +
      τ/4*((1+a)*s*p) + τ⁻¹*(τ^2*p^2*s) ≤ 11/2*τ*s*p := by
    have hv : 8/5*(2+a) + 3/2*(1+τ) + (1+a)/4 + p ≤ 11/2 := by
      linarith only [hp',ht.small_a,ht.small]
    convert mul_le_mul_of_nonneg_right hv (show 0 ≤ τ*s*p by positivity) using 1
    · field_simp
    · ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb,hmain,h₁,h₂,h₃,h₄,hc]

lemma displacement (ht : Tiny a τ) (hs : 0 < s) (G J : Δ → ℂ)
    (hG : (𝔼 ξ, ‖G ξ‖^2) ≤ (2+a)*s)
    (hJ : (𝔼 ξ, ‖J ξ‖^2) ≤ (1+τ)*s)
    (hm : (1-6*τ)*s ≤ (𝔼 ξ, G ξ*conj (J ξ)).re) :
    (𝔼 ξ, ‖G ξ - J ξ‖^2) ≤ (1+15*τ)*s := by
  simp only [norm_sub,expect_add_distrib,expect_sub_distrib,← mul_expect,← Complex.re_expect]
  linarith only [hG,hJ,hm,mul_le_mul_of_nonneg_right ht.linear hs.le,mul_nonneg ht.pos.le hs.le]

end Quartic5.Extreme

end
end

section

/-! Data returned by the endpoint argument for one label and one residue class. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace Quartic5.Extreme
open Edge Fejer Supply Orders

variable {R T : ℕ} {M : Level} {N : ℕ} [NeZero N]

/-- Physical conditions on the product test. -/
structure Test (R : ℕ) (M : Level) (T : ℕ) (ζ τ C : ℝ) (x : Residue.Ring M)
    (S : Grid N → ℂ) : Prop where
  bound : ∀ y, ‖S y‖ ≤ C / (rate M T * share M T)
  points : ∀ y, S y ≠ 0 →
    (∃ v ∈ box4 T, Residue.res M v = x ∧ reduce N v = y ∧ ¬good v) ∧
    SievePair.sigma N R T ζ y = (SievePair.density R T ζ)⁻¹ ∧
    1/2 ≤ SievePair.weight N R T ζ (1-τ) y

/-- All Fourier averages use the counting probability on the dual group. -/
structure Output (t η ζ τ κ₀ : ℝ) (z : Quad) (R : ℕ) (M : Level) (E T : ℕ) [NeZero E]
    [DecidableEq (Residue.Ring M)] (x : Residue.Ring M) (j : Orders.Label E)
    (g : Grid N → ℂ) (W : Finset (Freq N)) : Prop where
  norm : (𝔼 ξ, ‖Fejer.wave g ξ‖^2) ≤ (2+3*τ)*share M T
  mix : (1-6*τ)*share M T ≤
    (𝔼 ξ, Fejer.wave g ξ * conj (Edge.wave (bulk M T x) ξ)).re
  gap : (𝔼 ξ, ‖Fejer.wave g ξ - Edge.wave (bulk M T x) ξ‖^2) ≤
    (1+15*τ)*share M T
  volume : (𝔼 ξ : Freq N, if ξ ∈ W then (1:ℝ) else 0) ≤ (T:ℝ)^(-4+κ₀)
  coeff : ∀ ξ ∈ W, 1-3*τ ≤ ‖Cell.coeff z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖
  include_top : ∀ ξ, 1-τ^2 ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ →
    1/2 ≤ Cell.rms (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ) → ξ ∈ W
  adjusted : ∀ ξ ∈ W, 1-2*τ ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖
  outside : ∀ ξ ∉ W, ‖Fejer.wave g ξ‖ ≤
    ((logSize T)^20)⁻¹ * ‖Edge.wave (Cell.part (Residue.res M) (primeBox T) x) ξ‖ / rate M T
  test : ∀ {C : ℝ}, 0 < C → ∀ {S : Grid N → ℂ}, Test R M T ζ τ C x S →
    (∑ y, ‖S y‖ * ‖g y‖^2) ≤ 60*C*τ

end Quartic5.Extreme

end
end

section

/-! The simultaneous upper estimate and the endpoint information used by the outer argument. -/
noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate BigOperators
namespace Quartic5.Extreme
open Edge Fejer Supply Orders Balance

def AtSize (t η δ a τ κ₀ ζ : ℝ) (z : Quad) (R : ℕ) (M : Level) (E T N : ℕ)
    [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)] : Prop :=
  slice_bound t η δ a z M E T N Cell.rms ∧
  ∀ (j : Orders.Label E) (x : Residue.Ring M), IsUnit x →
    (2-100*a)*budget M T ≤
      charge (rated t η δ z E T (Budget.single j))
        (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) x)) →
      ∃ (g : Grid N → ℂ) (W : Finset (Freq N)), Output t η ζ τ κ₀ z R M E T x j g W

def Result (t : ℝ) (z : Quad) : Prop :=
  ∀ {a τ η δ β κ₀ : ℝ}, 0 < a → 0 < τ → τ ≤ 1/10000 → 0 < β →
    15*τ < κ₀ → 100*a ≤ 1/100000000*τ^6 →
    regular η → 1000*η ≤ a → 0 < δ → δ ≤ 1/2 →
    ∃ ζ ∈ Set.Ioo (0:ℝ) 4, ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ β ∧
      ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
        [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
      ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → Supply.level N ≤ mainModulus R →
        AtSize t η δ a τ κ₀ ζ z R (mainModulus R) (exponent R) T N

end Quartic5.Extreme

end
end

section

/-! The comparison with a common sieve level for the retained layers. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Extreme
open Fejer Edge Supply Orders Quartic5.Field

variable {ι : Type} [Fintype ι] {α : ι → ℝ}
  {τ a u ζ K c C κ e : ℝ} {R T N : ℕ} {M : Level}

lemma trim_piece [NeZero N] {f : Grid N → ℂ} {x : O} {d d' : ℝ}
    (h : SievePair.Piece R T M x ζ u K c C κ d f) (hT : 2 ≤ T) (hd : d' ≤ d) :
    SievePair.Piece R T M x ζ u K c C κ d' f :=
  ⟨h.main.weaken (fun _ _ _ hh => le_trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add_left hd _) (logSize_pos hT).le)) hh) le_rfl,h.short,h.wave⟩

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

def Second (R T : ℕ) (M : Level) (N : ℕ) [NeZero N] [DecidableEq (Residue.Ring M)]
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
    (hdT (Sieve.smallLimit T) (T^2) (Sieve.selLevel_bound hd (by omega)))
    (fun X hX => (hm N hN X hX).1) (ht N hN)

end Quartic5.Extreme

end
end

section

/-! The box indicator as the constant term on the residue class. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
namespace Quartic5.Extreme
open Fejer Edge Supply Orders

variable {a τ t η : ℝ} {z : Quad} {M : Level} {E T N : ℕ} [NeZero N]

lemma bulk_late [NeZero M] (ht : 0 < τ) :
    ∀ᶠ T : ℕ in atTop, ∀ x : Residue.Ring M,
      ((bulk M T x).card : ℝ) ≤ (1+τ)*share M T := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16*(idx M:ℝ)^2/τ))] with T hT x
  have hh : 16*(idx M:ℝ)^2 ≤ τ*(2*T+1) := by
    linarith only [(div_le_iff₀ ht).mp hT,ht,mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) T)]
  have hm : 0 < (idx M:ℝ) := by exact_mod_cast idx_pos (level_pos M)
  have hb : 16*(2*(T:ℝ)+1)^3*idx M ≤ τ*share M T := by
    rw [share,volume,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2*(T:ℝ)+1)^3 by positivity)]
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
    (𝔼 ξ, Fejer.wave (Packet.single N M T x) ξ * conj (Edge.wave (bulk M T x) ξ)).re =
      ((Cell.part (Residue.res M) (primeBox T) x).card:ℝ) := by
  have hs (y : Grid N) (hy : Packet.single N M T x y ≠ 0) :
      ∃ v ∈ bulk M T x, reduce N v = y := by
    obtain ⟨v,hv,he⟩ := Packet.single_support hy
    exact ⟨v,bulk_mem.mpr ⟨Packet.part_small hv,(mem_filter.mp hv).2⟩,he⟩
  rw [bulkSignal_mixed hN hs,Complex.re_sum,← Packet.single_norm_pow hN x (show 0 < 2 by decide)]
  exact sum_congr rfl fun y _ => by unfold Packet.single; split <;> simp

structure Anchor (t η a τ : ℝ) (z : Quad) (M : Level) (E T N : ℕ) [NeZero E] [NeZero N]
    [DecidableEq (Residue.Ring M)] : Prop where
  size : 1 < T
  rare : rate M T ≤ 1/10
  prime : ∀ x : Residue.Ring M, IsUnit x →
    (1-τ/2)*share M T*rate M T ≤ (𝔼 ξ, Fejer.wave (Packet.single N M T x) ξ *
      conj (Edge.wave (bulk M T x) ξ)).re
  energy : ∀ x : Residue.Ring M, IsUnit x →
    (𝔼 ξ, ‖Fejer.wave (Packet.single N M T x) ξ‖^2) ≤ (1+a)*share M T*rate M T
  mass : ∀ x : Residue.Ring M, (𝔼 ξ : Freq N, ‖Edge.wave (bulk M T x) ξ‖^2) ≤
    (1+τ)*share M T
  outside : ∀ (x : Residue.Ring M) (j : Orders.Label E) (Z : Finset (Freq N)),
    (∀ ξ, 1-τ^2 ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ →
      1/2 ≤ Cell.rms (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ) → ξ ∈ Z) →
    (𝔼 ξ, if ξ ∈ Z then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
      τ^2 * rate M T ^ 2 * share M T

theorem anchor_late [NeZero M] (ht : Tiny a τ) (r : Root t) (hη : regular η) (z : Quad)
    (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N →
      Anchor t η a τ z M E T N := by
  have hM := level_pos M
  filter_upwards [bulk_late (M := M) ht.pos,prime_lower ht.pos hM,
    Packet.single_bounds ht.apos hM,outside_top r hη z ht.pos ht.le_one he hm,
    (rate_zero M).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)),
    eventually_gt_atTop (1:ℕ)] with T hb hp hs ho hr hT N _ hN
  refine ⟨hT,hr.le,?_,?_,?_,ho N hN⟩
  · intro x hx
    rw [prime_inner hN]
    exact hp x hx
  · intro x hx
    rw [wave_mass]
    exact (hs N hN x hx).1
  · intro x
    rw [bulkSignal_mass hN]
    exact hb x

variable {ι : Type} [Fintype ι] {α : ι → ℝ} {φ : ι → Freq N → ℝ}

lemma Anchor.mix (h : Anchor t η a τ z M E T N) (ht : Tiny a τ) (hm : 0 < M)
    {x : Residue.Ring M} (hx : IsUnit x) (j : Orders.Label E)
    (hg : Gate α φ)
    (hw : ∀ ξ : Freq N,
      1-τ^2 ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ →
      1/2 ≤ Cell.rms (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ) →
      1-2*τ ≤ mask τ α φ ξ)
    (hu : amount (Packet.single N M T x) τ α φ ≤ (2+a)*budget M T) :
    (1-6*τ)*share M T ≤ (𝔼 ξ, Fejer.wave (signal (Packet.single N M T x)
        (rate M T) τ α φ) ξ * conj (Edge.wave (bulk M T x) ξ)).re := by
  let Z : Finset (Freq N) := univ.filter fun ξ => 1-2*τ ≤ mask τ α φ ξ
  have ho := h.outside x j Z (fun ξ ha hb => mem_filter.mpr ⟨mem_univ _,hw ξ ha hb⟩)
  rw [amount_eq] at hu
  simp_rw [signal_wave]
  refine mixed_average ht (rate_pos hm h.size) h.rare (share_pos hm T) Z _ _
    (fun ξ => (1-τ)*mask τ α φ ξ) (hg.scalar_range ht) ?_
    (h.prime x hx) (h.energy x hx) (h.mass x) hu ho
  intro ξ hξ
  have hl := mul_le_mul_of_nonneg_left (mem_filter.mp hξ).2 (sub_nonneg.mpr ht.le_one)
  linarith only [hl,sq_nonneg τ]

end Quartic5.Extreme

end
end

section

/-! The lifted cost for one invertible label. Centering over the residue
characters does not change either the rating or the observed cost. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Extreme
open Fejer Edge Supply Orders

variable {M : Level} {E T N : ℕ} [NeZero E] [NeZero N] {z : Quad} {t η τ a δ u r B d : ℝ}

def value (t η : ℝ) (z : Quad) (E T : ℕ) [NeZero E] (ξ : Freq N) :=
  Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ

def probe (t η : ℝ) (z : Quad) (E T : ℕ) [NeZero E] (j : Orders.Label E) (ξ : Freq N) :=
  discounted η (fun b => lift (min 1 (Budget.single j b))) (value t η z E T ξ)

abbrev toll (t η δ : ℝ) (z : Quad) (E T : ℕ) [NeZero E] (j : Orders.Label E) (ξ : Freq N) :=
  rated t η δ z E T (Budget.single j) ξ

lemma single_shape (j : Orders.Label E) : Shape (Budget.single j) :=
  Or.inl ⟨j,rfl⟩

lemma toll_range (j : Orders.Label E) (ξ : Freq N) :
    toll t η δ z E T j ξ ∈ Set.Icc (0:ℝ) 1 :=
  Layers.in_range (single_shape j) ξ

lemma near_cost (hδ : δ ≤ 1/2) (j : Orders.Label E) (ξ : Freq N)
    (hn : 1-τ^2 ≤ ‖value t η z E T ξ j‖) (hm : 1/2 ≤ Cell.rms (value t η z E T ξ)) :
    1-τ^2 ≤ toll t η δ z E T j ξ := by
  change 1-τ^2 ≤ Cell.gate δ (value t η z E T ξ) * min 1 (Budget.single j (value t η z E T ξ))
  rw [Cell.gate,ite_eq_left (hδ.trans hm),one_mul]
  exact le_min (sub_le_self _ (sq_nonneg _)) (hn.trans (le_max_right _ _))

lemma lift_gap {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    lift x ≤ (1+x)/2 := by
  have hx' : (1-x)^2 ≤ 1-x := by nlinarith only [hx.1,hx.2]
  rw [lift]
  linarith only [mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (1-x)),hx',hx.2]

def Balanced (t η τ : ℝ) (E T : ℕ) [NeZero E] : Prop :=
  ∀ j : Orders.Label E, |Cell.ratio (poolLabel (labelMap E)) (pool3 t η T) j-1| < τ

namespace Balanced

variable (h : Balanced t η τ E T)
include h

lemma adjust (ξ : Freq N) (j : Orders.Label E) :
    ‖value t η z E T ξ j‖ ≤
      ‖Cell.coeff z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ + τ := by
  let q := poolLabel (labelMap E)
  let U := pool3 t η T
  have hb : |Cell.ratio q U j| ≤ 1+τ := by
    rcases abs_lt.mp (h j) with ⟨hl,hu⟩
    exact abs_le.mpr ⟨by unfold q U; linarith only [hl],by unfold q U; linarith only [hu]⟩
  have ht : 0 ≤ τ := (abs_nonneg _).trans (h j).le
  rw [value,Cell.adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hn := Cell.coeff_bound z q U ξ j
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by
    change (1+τ) * ‖Cell.coeff z q U ξ j‖ ≤ ‖Cell.coeff z q U ξ j‖ + τ
    linarith only [mul_le_mul_of_nonneg_left hn ht])

lemma energy (hτ : 0 < τ) (ξ : Freq N) :
    Cell.rms (value t η z E T ξ) ≤ 1+τ := by
  have hb : (𝔼 j, ‖value t η z E T ξ j‖^2) ≤ (1+τ)^2 := by
    refine expect_le univ_nonempty fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    exact (h.adjust ξ j).trans (add_le_add_left (Cell.coeff_bound _ _ _ _ _) _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,hb⟩

lemma probe_low (ht : Tiny a τ) (hη : 0 < η) (j : Orders.Label E) (ξ : Freq N)
    (hn : ‖value t η z E T ξ j‖ ≤ 1-2*τ) :
    probe t η z E T j ξ ≤ 1-τ := by
  let v := value t η z E T ξ
  let x := min 1 (Budget.single j v)
  have hx : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one ((single_shape j).nonneg _),min_le_left _ _⟩
  have hy : x ≤ 1-2*τ :=
    (min_le_right _ _).trans (max_le (by
      have hu : Cell.rms v ≤ 1+τ := h.energy ht.pos ξ
      linarith only [hu,ht.small]) hn)
  change (1-5*η)*min 1 (lift x) ≤ _
  rw [min_eq_right (lift_le_one hx.1 hx.2)]
  exact (mul_le_of_le_one_left (lift_nonneg hx.1) (by linarith only [hη])).trans
    ((lift_gap hx).trans (by linarith only [hy]))

end Balanced

variable [Fintype (Residue.Ring M)] {hd : Supply.level N ≤ M}

lemma cost_turn (hd : Supply.level N ≤ M) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Orders.Label E) (ξ : Freq N) (ψ : AddChar (Residue.Ring M) ℂ) :
    let f := value t η z E T
    let ξ' := Twist.turn (Residue.project hd) ξ ψ
    Cell.rms (f ξ') = Cell.rms (f ξ) ∧ Budget.single j (f ξ') = Budget.single j (f ξ) := by
  have hu (v) (hv : v ∈ pool3 t η T) :
      Residue.project hd (reduce N (prod v z)) =
        Covers.displace he hm z (poolLabel (labelMap E) v) :=
    (Residue.project_reduce hd _).trans (step_label he hm z hv)
  have hr := Cell.rms_turn (Residue.project hd) z _ _ _ hu ξ ψ
  refine ⟨hr,?_⟩
  dsimp only [value,Budget.single]
  rw [hr]
  simp only [Cell.adjusted,Cell.coeff_turn _ _ _ _ _ hu,norm_mul,AddChar.norm_apply,mul_one]

lemma probe_stable (hd : Supply.level N ≤ M) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Orders.Label E) : Stable hd (probe t η z E T j) := by
  intro ξ ψ
  simp only [probe,discounted,(cost_turn (t:=t) (η:=η) (T:=T) (z:=z) hd he hm j ξ ψ).2]

lemma toll_stable (hd : Supply.level N ≤ M) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Orders.Label E) : Stable hd (toll t η δ z E T j) := by
  intro ξ ψ
  have hb := cost_turn (t:=t) (η:=η) (T:=T) (z:=z) hd he hm j ξ ψ
  change Cell.gate δ (value t η z E T _) * min 1 (Budget.single j (value t η z E T _)) =
    Cell.gate δ (value t η z E T ξ) * min 1 (Budget.single j (value t η z E T ξ))
  rw [Cell.gate,Cell.gate,hb.1,hb.2]

variable {n : ℕ} {p : Freq N → ℝ} {J : Index u → Freq N → ℝ}
  {j : Orders.Label E} {l : Layers u δ}

lemma lifted_gain (ha : 0 < a)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 2000*u ≤ a*δ) (hη : 1000*η ≤ a)
    (hn : 0 < n) (hd : Supply.level N ≤ M)
    (hs : Stable hd (toll t η δ z E T j))
    (h : PolynomialInput r B u (Packet.score t η T E z) p (probe t η z E T j))
    (hJ : ∀ i, Active i d (probe t η z E T j) (J i))
    (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (ξ : Freq N) :
    (1-a)*lift (toll t η δ z E T j ξ) ≤
      ∑ i, alpha i * l.weight hd n (Packet.score t η T E z) p i (J i) ξ := by
  simp only [Layers.weight,center,mul_expect,← expect_sum_comm]
  refine le_expect univ_nonempty fun ψ _ => ?_
  have hh := l.lifted_raw_bound ha hδ hδ' hu hη hn (single_shape j) h hJ he
    (Twist.turn (Residue.project hd) ξ ψ)
  change (1-a/50)*lift (toll t η δ z E T j _) ≤ _ at hh
  rw [hs ξ ψ] at hh
  exact (mul_le_mul_of_nonneg_right (by linarith only [ha])
    (lift_nonneg (toll_range j ξ).1)).trans hh

end Quartic5.Extreme

end
end

section

/-! First moment of a spread test and the volume of the retained frequencies. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Extreme
open Fejer Edge
open Trials

variable {M : Level} {N : ℕ} [NeZero N] {A B R : ℝ}

lemma spread_mean {F : Freq N → ℂ} (h : Spread M R A B F) (ha : 0 < A) :
    ‖𝔼 ξ, F ξ‖ ≤ B / A := by
  simpa only [synth,neg_zero,AddChar.map_zero_eq_one,mul_one] using h.maximal ha 0

lemma center_mean [Fintype (Residue.Ring M)] (hd : Supply.level N ≤ M) (f : Freq N → ℝ) :
    (𝔼 ξ, center hd f ξ) = 𝔼 ξ, f ξ := by
  have h := center_synth hd f 0
  simp only [synth,map_zero,ite_true,neg_zero,AddChar.map_zero_eq_one,mul_one,
    ← Complex.ofReal_expect] at h
  exact Complex.ofReal_injective h

variable {u δ κ L r V d τ : ℝ} {b p J f : Freq N → ℝ}
  {l : Layers u δ} {i : Index u} {n : ℕ}

lemma weight_volume [Fintype (Residue.Ring M)] (hd : Supply.level N ≤ M)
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

end Quartic5.Extreme

end
end

section

/-! The threshold may lose any fixed power of the logarithm. -/
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace Quartic5.Extreme
open Real Fejer Desieve

variable {τ κ₀ a u δ : ℝ}

def cut (T : ℕ) := ((logSize T)^20)⁻¹

lemma saving {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * exp (-d * (logSize T)^r) < cut T := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20/r) d hd).comp
    ((tendsto_rpow_atTop hr).comp logSize_lim)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 2] with T ht hT
  change C * ((logSize T ^ r)^(20/r) * exp (-d*logSize T ^ r)) < 1 at ht
  have hL := logSize_pos hT
  rw [← rpow_mul hL.le,show r*(20/r) = 20 by field_simp,
    show (20:ℝ) = ((20:ℕ):ℝ) by norm_num,rpow_natCast] at ht
  rw [cut,← one_div,lt_div_iff₀ (pow_pos hL 20)]
  exact lt_of_eq_of_lt (by ring) ht

structure Room (l : Layers u δ) (τ κ₀ : ℝ) (T : ℕ) : Prop where
  pos : 0 < cut T
  low : cut T ≤ 1-2*τ
  leak : (Fintype.card (Index u):ℝ)*l.leakage (rounds T) < cut T
  count : (Fintype.card (Index u):ℝ)*exp (-(1-τ)*logSize T) ≤
    (T:ℝ)^(-4+κ₀)*cut T

theorem room_late (h : Tiny a τ) (hk : 15*τ < κ₀) (l : Layers u δ) :
    ∀ᶠ T : ℕ in atTop, Room l τ κ₀ T := by
  let n := (Fintype.card (Index u):ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 < κ₀/4-τ := by linarith only [h.pos,hk]
  have hu := l.good.pos
  have hR := l.good.count
  have he : 0 < (u^2/2)*l.R := by positivity
  filter_upwards [saving hd zero_lt_one n,saving he (by norm_num : (0:ℝ)<0.384) (n*2),
    logSize_lim.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2]
    with T hl he' hL hT
  have hp := logSize_pos hT
  refine ⟨inv_pos.mpr (pow_pos hp _),?_,?_,?_⟩
  · have hpow : 2 ≤ (logSize T)^20 :=
      hL.trans (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hL) (by decide))
    have hu' := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpow
    rw [one_div] at hu'
    exact hu'.trans (by linarith only [h.small])
  · have hn' : (logSize T)^(0.384:ℝ) ≤ (rounds T:ℝ)^6 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ (logSize T)^(0.064:ℝ))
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
      (rpow_pos_of_pos hT' (-4+κ₀)).le)
    rw [rpow_def_of_pos hT',mul_left_comm _ n,← exp_add]
    exact le_of_eq (congrArg (fun v => n*exp v) (by unfold logSize; ring))

end Quartic5.Extreme

end
end

section

/-! Transfer from the experiments to a sparse set of high weight. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Extreme
open Fejer Edge Supply Orders
open Desieve (rounds)

variable {M : Level} {E T N : ℕ} [NeZero N] [NeZero E] {z : Quad}
  {t η τ κ₀ a δ u κ K₀ D B K ε H₀ V c : ℝ}
  {p : Freq N → ℝ} {l : Layers u δ}
  {j : Orders.Label E} {φ J : Index u → Freq N → ℝ}

def support (τ : ℝ) (T : ℕ) (φ : Index u → Freq N → ℝ) :=
  univ.filter fun ξ => cut T ≤ mask τ alpha φ ξ

structure Bundle (t η δ a τ κ₀ : ℝ) (z : Quad) (E T : ℕ) [NeZero E]
    (j : Orders.Label E) (φ : Index u → Freq N → ℝ) : Prop where
  gate : Gate alpha φ
  major : ∀ ξ, (1-a)*lift (toll t η δ z E T j ξ) ≤ ∑ i, alpha i*φ i ξ
  full : ∀ ξ, 1-τ^2 ≤ ‖value t η z E T ξ j‖ → 1/2 ≤ Cell.rms (value t η z E T ξ) →
    1-2*τ ≤ mask τ alpha φ ξ
  volume : (𝔼 ξ, if ξ ∈ support τ T φ then (1:ℝ) else 0) ≤ (T:ℝ)^(-4+κ₀)
  near : ∀ ξ ∈ support τ T φ, 1-2*τ ≤ ‖value t η z E T ξ j‖
  capture : ∀ ξ, 1-τ^2 ≤ ‖value t η z E T ξ j‖ → 1/2 ≤ Cell.rms (value t η z E T ξ) →
    ξ ∈ support τ T φ

lemma outside_mask {ξ : Freq N} (hh : ξ ∉ support τ T φ) :
    mask τ alpha φ ξ ≤ cut T := by
  exact le_of_not_ge fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)

variable [Fintype (Residue.Ring M)] {hd : Supply.level N ≤ M}

def fees (l : Layers u δ) (hd : Supply.level N ≤ M) (T : ℕ) (b p : Freq N → ℝ)
    (J : Index u → Freq N → ℝ) (i : Index u) :=
  l.weight hd (rounds T) b p i (J i)

lemma volume_bound
    (h : Profile l hd T η K₀ D B K ε H₀ κ V c (Packet.score t η T E z) p (probe t η z E T j))
    (hJ : ∀ i, Captured M (extent T η) (logSize T) (alpha i+u) κ u V (probe t η z E T j) (J i))
    (hr : Room l τ κ₀ T) (hk : 2*κ ≤ u) :
    (𝔼 ξ, if ξ ∈ support τ T (fees l hd T (Packet.score t η T E z) p J)
      then (1:ℝ) else 0) ≤ (T:ℝ)^(-4+κ₀) := by
  let b := Packet.score (N:=N) t η T E z
  refine level_count (s := selected τ (alpha (u:=u))) (φ := fees l hd T b p J)
    (fun i ξ => (l.weight_bounds h.poly h.stable _ i (hJ i).range ξ).1)
    ?_ (Real.exp_pos _).le hr.pos hr.count
  intro i hi
  refine (weight_volume hd l h.poly (hJ i) _).trans ?_
  rw [← Real.exp_sub, Real.exp_le_exp]
  have hu : 1-τ ≤ alpha i := (mem_filter.mp hi).2
  have hm : 2*κ-(alpha i+u) ≤ -(1-τ) := by linarith only [hu,hk]
  linarith only [mul_le_mul_of_nonneg_right hm (logSize_pos h.large).le]

lemma near_bound
    (h : Profile l hd T η K₀ D B K ε H₀ κ V c (Packet.score t η T E z) p (probe t η z E T j))
    (hJ : ∀ i, Captured M (extent T η) (logSize T) (alpha i+u) κ u V (probe t η z E T j) (J i))
    (hr : Room l τ κ₀ T) (ht : Tiny a τ) (hη : 0 < η)
    (hb : Balanced t η τ E T) (hs : Stable hd (probe t η z E T j))
    (ξ : Freq N) (hξ : ξ ∈ support τ T (fees l hd T (Packet.score t η T E z) p J)) :
    1-2*τ ≤ ‖value t η z E T ξ j‖ := by
  by_contra! hn
  have hl := hb.probe_low ht hη j ξ hn.le
  refine (not_le.mpr ?_) (mem_filter.mp hξ).2
  refine level_low (s := selected τ (alpha (u:=u)))
    (w := fun i => fees l hd T (Packet.score t η T E z) p J i ξ)
    ?_ (l.leakage_pos _).le hr.leak
  intro i hi
  have hu : 1-τ ≤ alpha i := (mem_filter.mp hi).2
  refine expect_le univ_nonempty fun ψ _ => ?_
  let v := Twist.turn (Residue.project hd) ξ ψ
  refine (l.raw_bounds h.poly _ i (hJ i).range v).2.trans
    (l.good.band_low h.heights.active (h.poly.range v) (h.poly.accuracy v) ?_)
  have hm : probe t η z E T j v ≤ 1-τ := (hs ξ ψ).trans_le hl
  exact (hm.trans hu).trans (le_add_of_nonneg_right (by have := l.good.pos; positivity))

theorem packed
    (h : Profile l hd T η K₀ D B K ε H₀ κ V c (Packet.score t η T E z) p (probe t η z E T j))
    (hJ : ∀ i, Captured M (extent T η) (logSize T) (alpha i+u) κ u V (probe t η z E T j) (J i))
    (hr : Room l τ κ₀ T) (ht : Tiny a τ) (hη : regular η)
    (hb : Balanced t η τ E T) (hk : 2*κ ≤ u)
    (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 2000*u ≤ a*δ) (hη' : 1000*η ≤ a)
    (herr : Fintype.card (Index u)*(l.leakage (rounds T) + missed u V (logSize T)) ≤ u) :
    Bundle t η δ a τ κ₀ z E T j (fees l hd T (Packet.score t η T E z) p J) := by
  let φ := fees l hd T (Packet.score t η T E z) p J
  have hg : Gate alpha φ :=
    ⟨fun i => ⟨l.good.pos.le.trans (alpha_bounds l.good.pos i).1,(alpha_bounds l.good.pos i).2⟩,
      fun i ξ => (l.weight_bounds h.poly h.stable _ i (hJ i).range ξ).1,
      l.weight_total hd h.poly _ (J := J) (fun i => (hJ i).range)⟩
  have ha (ξ) : (1-a)*lift (toll t η δ z E T j ξ) ≤ ∑ i, alpha i * φ i ξ :=
    lifted_gain ht.apos hδ hδ' hu hη' h.heights.active hd
      (toll_stable hd he hm j) h.poly (J := J) (l := l) (fun i => (hJ i).active) herr ξ
  have hv (ξ : Freq N) (h₁ : 1-τ^2 ≤ ‖value t η z E T ξ j‖)
      (h₂ : 1/2 ≤ Cell.rms (value t η z E T ξ)) : 1-2*τ ≤ mask τ alpha φ ξ :=
    ht.top_mass (ha ξ) (hg.value_upper ht.le_one ξ) (near_cost hδ' j ξ h₁ h₂)
  exact ⟨hg,ha,hv,volume_bound h hJ hr hk,
    near_bound h hJ hr ht hη.1 hb (probe_stable hd he hm j),
    fun ξ hn hq => mem_filter.mpr ⟨mem_univ _,hr.low.trans (hv ξ hn hq)⟩⟩

end Quartic5.Extreme

end
end

section

/-! Endpoint witness in the physical grid. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Extreme
open Edge Fejer Orders Supply Quartic5.Field

variable {R : ℕ} {M : Level} {E T N : ℕ} [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)]
  {ζ u K c C κ a τ κ₀ t η δ : ℝ} {z : Quad} {j : Orders.Label E}
  {φ : Index u → Freq N → ℝ}

theorem extract (hM : 0 < M) (hN : 32*T < N) (ht : Tiny a τ)
    (ha : Anchor t η a τ z M E T N) (hb : Balanced t η τ E T)
    (h : Bundle t η δ a τ κ₀ z E T j φ)
    (hsecond : Second R T M N ζ u K c C κ a τ (alpha (u:=u)))
    (x : O) (hx : IsUnit (Ideal.Quotient.mk (modulus M) x)) :
    let X := Ideal.Quotient.mk (modulus M) x
    let F := Packet.single N M T X
    (∀ i, SievePair.Piece R T M x ζ u K c C κ (alpha i) (piece F φ i)) →
    gain F alpha φ ≤ (2+a/4)*budget M T →
    (2-100*a)*budget M T ≤ Balance.charge (toll t η δ z E T j)
      (Edge.wave (N:=N) (Cell.part (Residue.res M) (primeBox T) X)) →
    Output t η ζ τ κ₀ z R M E T X j (signal F (rate M T) τ alpha φ) (support τ T φ) := by
  intro X F hpiece hgain hl
  have hp := rate_pos hM ha.size
  have hs := share_pos hM T
  have hB := budget_pos hM ha.size
  have hu : gain F alpha φ ≤ (2+a)*budget M T :=
    hgain.trans (mul_le_mul_of_nonneg_right (by linarith only [ht.apos]) hB.le)
  have hU := (h.gate.amount_le F τ).trans hu
  have hi : (2-7*τ)*budget M T ≤ amount F τ alpha φ := by
    refine h.gate.amount_ge ht F (toll t η δ z E T j) hB.le (toll_range j) h.major hu ?_
    unfold F
    simp_rw [Packet.single_wave hN X]
    exact hl
  have hnorm : (𝔼 ξ, ‖Fejer.wave (signal F (rate M T) τ alpha φ) ξ‖^2)
      ≤ (2+a)*share M T := h.gate.signal_norm ht hp F hu
  have hm := ha.mix ht hM hx j h.gate h.full hU
  refine ⟨hnorm.trans (mul_le_mul_of_nonneg_right
      (by linarith only [ht.linear,ht.pos]) hs.le),hm,
    displacement ht hs _ _ hnorm (ha.mass X) hm,h.volume,?_,h.capture,h.near,?_,?_⟩
  · intro ξ hξ
    linarith only [h.near ξ hξ,hb.adjust (z:=z) ξ j]
  · intro ξ hξ
    rw [← Packet.single_wave hN X]
    exact h.gate.signal_small ht hp F (outside_mask hξ)
  · exact hsecond x hx φ h.gate hpiece hi hU

end Quartic5.Extreme

end
end
