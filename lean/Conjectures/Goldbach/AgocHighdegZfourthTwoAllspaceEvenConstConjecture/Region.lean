import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticArch
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.ShapeSieve
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.ShellLaw
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.LocalWave

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SupplyLaw in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Independent sampling of two prime elements in specified real windows. -/

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Semi
open Edge

def measure (N : ℕ) (A B : Finset Triple) (y : Grid N) : ℂ :=
  𝔼 a ∈ A, 𝔼 b ∈ B, if reduce N (prod a b) = y then (1:ℂ) else 0

def sample {α : Type*} (N : ℕ) (J : Finset α) (A B : α → Finset Triple)
    (y : Grid N) : ℂ := 𝔼 i ∈ J, measure N (A i) (B i) y

variable {N : ℕ} [NeZero N] {α : Type*}

theorem measure_sum (A B : Finset Triple) (f : Grid N → ℂ) :
    (∑ y, measure N A B y * f y) = 𝔼 a ∈ A, 𝔼 b ∈ B, f (reduce N (prod a b)) := by
  simp only [measure, expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp [ite_mul]

theorem wave_measure (A B : Finset Triple) (ξ : Freq N) :
    Qrt2.Fejer.wave (measure N A B) ξ = 𝔼 a ∈ A, 𝔼 b ∈ B, ξ (reduce N (prod a b)) :=
  measure_sum A B ξ

theorem sample_sum (J : Finset α) (A B : α → Finset Triple) (f : Grid N → ℂ) :
    (∑ y, sample N J A B y * f y) =
      𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i, f (reduce N (prod a b)) := by
  simp only [sample,expect_mul]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun i _ => measure_sum _ _ f

theorem wave_sample (J : Finset α) (A B : α → Finset Triple) (ξ : Freq N) :
    Qrt2.Fejer.wave (sample N J A B) ξ = 𝔼 i ∈ J, Qrt2.Fejer.wave (measure N (A i) (B i)) ξ := by
  simp only [sample,Qrt2.Fejer.wave,expect_mul]
  rw [expect_sum_comm]

end Qrt2.Semi

end
end

section

/-! Convexity for the restricted Fourier norm under independent sampling. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Semi
open Edge

variable {N : ℕ} [NeZero N] {α : Type*} {J : Finset α}

theorem jensen (hJ : J.Nonempty) (f : α → ℂ) :
    ‖𝔼 i ∈ J, f i‖^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
  let m := 𝔼 i ∈ J, ‖f i‖
  have h : m^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
    have h₁ := expect_le_expect (s:=J) (fun i _ =>
      show 2*m*‖f i‖-m^2 ≤ ‖f i‖^2 by nlinarith [sq_nonneg (‖f i‖-m)])
    rw [expect_sub_distrib, ← mul_expect, expect_const hJ] at h₁
    change 2*m*m-m^2 ≤ _ at h₁
    linarith only [h₁]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Qrt2.Fejer.norm_expect_le_avg J f) 2).trans h

theorem wave_sample_sub (hJ : J.Nonempty) (A B : α → Finset Triple) (ξ : Freq N) (z : ℂ) :
    ‖Qrt2.Fejer.wave (sample N J A B) ξ - z‖^2 ≤
      𝔼 i ∈ J, ‖Qrt2.Fejer.wave (measure N (A i) (B i)) ξ - z‖^2 := by
  rw [wave_sample]
  simpa only [expect_sub_distrib,expect_const hJ] using
    jensen hJ (fun i => Qrt2.Fejer.wave (measure N (A i) (B i)) ξ - z)

theorem wave_sample_bound (hJ : J.Nonempty) (A B : α → Finset Triple)
    (W : Finset (Freq N)) (f : Freq N → ℂ) {C : ℝ}
    (h : ∀ i ∈ J,
      (𝔼 ξ : Freq N, if ξ ∈ W then ‖Qrt2.Fejer.wave (measure N (A i) (B i)) ξ - f ξ‖^2
        else 0) ≤ C) :
    (𝔼 ξ : Freq N, if ξ ∈ W then ‖Qrt2.Fejer.wave (sample N J A B) ξ - f ξ‖^2
      else 0) ≤ C := by
  have hh := expect_le_expect h
  rw [expect_const hJ, expect_comm] at hh
  refine le_trans (expect_le_expect ?_) hh
  intro ξ _
  by_cases hξ : ξ ∈ W
  · simp only [ite_eq_left hξ]
    exact wave_sample_sub hJ A B ξ _
  simp only [ite_eq_right hξ,expect_const hJ, le_refl]

end Qrt2.Semi

end
end

section

/-! Counting mass and atom size for a product law with unique factor labels. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Qrt2.Semi
open Edge

variable {N : ℕ} {α : Type*} {J : Finset α} {A B : α → Finset Triple}
    {i : α} {a b : Triple} {y : Grid N}

theorem sample_hit (hy : sample N J A B y ≠ 0) :
    ∃ i ∈ J, ∃ a ∈ A i, ∃ b ∈ B i, reduce N (prod a b) = y := by
  unfold sample measure at hy
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_expect_ne_zero hy
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_expect_ne_zero h
  obtain ⟨b,hb,h⟩ := exists_ne_zero_of_expect_ne_zero h
  exact ⟨i,hi,a,ha,b,hb,by simpa using h⟩

theorem sample_atom (hi : i ∈ J) (ha : a ∈ A i) (hb : b ∈ B i)
    (hy : reduce N (prod a b) = y)
    (hu : ∀ j ∈ J, ∀ c ∈ A j, ∀ e ∈ B j,
      reduce N (prod c e) = y → i = j ∧ a = c ∧ b = e) :
    sample N J A B y = (((J.card : ℝ) * (A i).card * (B i).card)⁻¹ : ℝ) := by
  simp only [sample, measure, expect_eq_sum_div_card]
  rw [sum_eq_single_of_mem i hi]
  · rw [sum_eq_single_of_mem a ha]
    · rw [sum_eq_single_of_mem b hb]
      · simp only [hy,ite_true,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      intro e he hne
      exact ite_eq_right (fun h => hne (hu i hi a ha e he h).2.2.symm)
    intro c hc hne
    rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu i hi c hc e he h).2.1.symm))]
    exact zero_div _
  intro j hj hne
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun c hc => ?_))
  rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu j hj c hc e he h).1.symm))]
  exact zero_div _

theorem sample_re_norm (y : Grid N) :
    (sample N J A B y).re = ‖sample N J A B y‖ := by
  have h : sample N J A B y = ((𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i,
      if reduce N (prod a b) = y then (1:ℝ) else 0 : ℝ) : ℂ) := by
    simp only [sample, measure, expect_eq_sum_div_card,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast,apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [h,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg (expect_nonneg (fun _ _ => expect_nonneg
    (fun _ _ => expect_nonneg (fun _ _ => by split <;> norm_num))))).symm

theorem sample_total [NeZero N] (hJ : J.Nonempty) (h : ∀ i ∈ J,
    (A i).Nonempty ∧ (B i).Nonempty) :
    (∑ y, ‖sample N J A B y‖) = 1 ∧ (∑ y, (sample N J A B y).re) = 1 := by
  have h₁ : (∑ y, sample N J A B y) = 1 := by
    have h' := sample_sum (N:=N) J A B (fun _ => 1)
    simp only [mul_one] at h'
    rw [h',← expect_const hJ (1:ℂ)]
    apply expect_congr rfl
    intro i hi
    simp only [expect_const (h i hi).1, expect_const (h i hi).2, expect_const hJ]
  have h₂ : (∑ y, (sample N J A B y).re) = 1 := by
    rw [← Complex.re_sum,h₁,Complex.one_re]
  exact ⟨by simp_rw [← sample_re_norm]; exact h₂,h₂⟩

end Qrt2.Semi

end
end

section

/-! Prime counts in bounded Jordan regions at the complex places. -/

open Filter Real Finset Metric
open scoped Classical Topology
noncomputable section

namespace Qrt2.Semi
open Supply

variable {t A H C ε r : ℝ} {m : ℕ} {Ω U : Set Space} {w : Residue.Ring m}

theorem primes_select (t : ℝ) (Ω : Set Space) (A : ℝ) (m : ℕ) (a : Triple) :
    primes t Ω A m (Residue.res m a) = select m a (lattice t Ω A) := by
  simp only [primes,select,lattice,dilate,Residue.res_eq]

theorem lattice_bound (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω) :
    ∃ H : ℝ, 0 < H ∧ ∀ A : ℝ, 0 < A → ∀ v ∈ lattice t Ω A, ‖v‖ ≤ H*A := by
  obtain ⟨L,hL⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨‖(equiv ht).symm.toContinuousLinearMap‖ * |L|+1, by positivity, ?_⟩
  intro A hA v hv
  have h := hL _ ((mem_lattice ht hb hA).mp hv)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),inv_mul_le_iff₀ hA] at h
  calc
    _ ≤ _ := norm_le_emb ht v
    _ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * (A*|L|) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le))
        (norm_nonneg _)
    _ ≤ _ := by linarith

private theorem padding (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hu : Bornology.IsBounded U) (hr : 0 < r) (hs : thickening r Ω ⊆ U) :
    ∃ H > 0, ∃ ε > 0, ∀ A : ℝ, 1 ≤ A →
      lattice t U A ⊆ box3 (extent H A) ∧
      ∀ v, ∀ u ∈ lattice t Ω A, ‖v-u‖ ≤ ε*extent H A → v ∈ lattice t U A := by
  obtain ⟨H,hH,h⟩ := lattice_bound ht hu
  let c := ‖(equiv ht).toContinuousLinearMap‖+1
  have hc : 0 < c := by unfold c; positivity
  let ε := r/(2*c*(H+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨H,hH,ε,he,?_⟩
  intro A hA
  have hA' := zero_lt_one.trans_le hA
  refine ⟨fun v hv => box_mem.mpr ((h A hA' v hv).trans (Nat.le_ceil _)),?_⟩
  intro v u hu' hv
  have hext : (extent H A:ℝ) ≤ (H+1)*A :=
    (Nat.ceil_lt_add_one (mul_pos hH hA').le).le.trans (by linarith)
  have h₀ : ‖emb t v - emb t u‖ < r*A := by
    rw [← emb_sub]
    calc
      _ ≤ _ := emb_le_norm ht (v-u)
      _ ≤ c * (ε*((H+1)*A)) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (hv.trans (mul_le_mul_of_nonneg_left hext he.le)) (norm_nonneg _) hc.le
      _ = r*A/2 := by unfold ε; field_simp
      _ < _ := by linarith [mul_pos hr hA']
  exact (mem_lattice ht hu hA').mpr (hs (mem_thickening_iff.mpr
    ⟨_,(mem_lattice ht hb hA').mp hu',dist_small hA' h₀⟩))

private theorem region_bounds (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hu : Bornology.IsBounded U) (hr : 0 < r) (hs : thickening r Ω ⊆ U)
    (hm : 0 < m) (hw : IsUnit w) :
    ∃ C > 0, ∃ H > 0, ∃ ε > 0, ∀ᶠ A : ℝ in atTop,
      (∀ V, V*A^4 ≤ (lattice t Ω A).card →
        lowerGuess m C ε H V A ≤ (primes t U A m w).card * log (A^4)/A^4) ∧
      (∀ V, ((lattice t U A).card:ℝ) ≤ V*A^4 →
        (primes t Ω A m w).card * log (A^4)/A^4 ≤ upperGuess m C ε H V A) := by
  obtain ⟨a,rfl⟩ := Residue.res_onto m w
  obtain ⟨H,hH,ε,he,hpad⟩ := padding ht hb hu hr hs
  obtain ⟨C,hc⟩ := geometry_exists
  refine ⟨C,zero_lt_one.trans_le hc.ge,H,hH,ε,he,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (extent_tendsto hH).eventually (ready_eventually hc he hm)] with A hA hB
  obtain ⟨hq,hnear⟩ := hpad A hA.le
  obtain ⟨hl,hu'⟩ := global_bounds hc he hm hB (residue_coprime hw) hq hnear
  have ha := zero_lt_one.trans hA
  have hg : 0 ≤ log (A^4) := log_nonneg (one_le_pow₀ hA.le)
  have hp := weightConstant_pos hm
  have hp' : 0 < log (upperCut C (extent H A)) :=
    log_pos (one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hB.large) (by decide))
  have hp'' : 0 < log (lowerCut (extent H A)) := log_pos (hB.large.trans_le hB.edge)
  constructor
  · intro V hv
    rw [primes_select,lowerGuess]
    gcongr
    refine le_trans ?_ hl
    gcongr
  intro V hv
  rw [primes_select,upperGuess]
  gcongr
  refine hu'.trans ?_
  gcongr

theorem prime_jordan (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant m * vol Ω)) := by
  have hp := weightConstant_pos hm
  apply tendsto_order.mpr
  constructor
  · intro b h
    let δ := vol Ω - b/weightConstant m
    have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀' hp).mpr h)
    obtain ⟨K,hK,hv,r,hr,hsub⟩ := jordan_inner hb hf hδ
    let U := thickening r K
    have hu : Bornology.IsBounded U := hK.isBounded.thickening
    have hn : thickening r U ⊆ Ω :=
      (thickening_thickening_subset r r K).trans hsub
    obtain ⟨C,hc,H,hH,ε,_,hreg⟩ := region_bounds ht hu hb hr hn hm hw
    have h₀ : b < weightConstant m * vol K := by
      rw [← div_lt_iff₀' hp]
      dsimp [δ] at hv
      linarith
    have h₁ := (tendsto_order.mp (lowerGuess_limit m hc hH ε (vol K))).1 _ h₀
    have h₂ : ∀ᶠ A : ℝ in atTop, radius ht 1 ≤ r*A :=
      (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
    filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
    exact hl.trans_le (hg.1 _ ((lattice_bounds ht hu hA hr').2 K (Set.Subset.refl _)))
  intro b h
  let δ := b/weightConstant m - vol Ω
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀' hp).mpr h)
  obtain ⟨r,hr,hv⟩ := jordan_outer hb hf hδ
  let U := thickening r Ω
  have hu : Bornology.IsBounded U := hb.thickening
  obtain ⟨C,_,H,hH,ε,_,hreg⟩ := region_bounds ht hb hu hr (Set.Subset.refl _) hm hw
  have h₀ : weightConstant m * vol (thickening (r+r) Ω) < b := by
    rw [← lt_div_iff₀' hp]
    dsimp [δ] at hv
    linarith
  have h₁ := (tendsto_order.mp (upperGuess_limit m hH C ε _)).2 _ h₀
  have h₂ : ∀ᶠ A : ℝ in atTop, radius ht 1 ≤ r*A :=
    (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
  filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
  refine lt_of_le_of_lt (hg.2 _ ?_) hl
  exact (lattice_bounds ht hu hA hr').1.trans (mul_le_mul_of_nonneg_right
    (vol_mono hb.thickening (thickening_thickening_subset r r Ω)) (by positivity))

theorem primes_limit (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0)
    (_h₀ : ∀ s ∈ closure Ω, ∀ i, place (ev s) i ≠ 0) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant m * vol Ω)) := prime_jordan ht hb hf hm hw

end Qrt2.Semi

end
end
