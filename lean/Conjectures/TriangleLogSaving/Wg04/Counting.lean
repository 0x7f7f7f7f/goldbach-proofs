import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.Wg04.Kernel

namespace Wg04Proof

open scoped Classical Topology
open Finset MeasureTheory Set Filter

noncomputable section

/-! ### Section 2: Zeta zero multiplicities, counting, energy, decoupling, and collar bounds -/

def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)

def multR (y : ℝ) : ℝ := (mult y : ℝ)

lemma multR_nonneg (y : ℝ) : 0 ≤ multR y := Nat.cast_nonneg _

def mass (S : Finset ℝ) : ℝ := ∑ y ∈ S, multR y

lemma mass_nonneg (S : Finset ℝ) : 0 ≤ mass S :=
  Finset.sum_nonneg (fun y _ => multR_nonneg y)

lemma mass_mono {A B : Finset ℝ} (h : A ⊆ B) : mass A ≤ mass B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun y _ _ => multR_nonneg y)

def complete (Γ : Finset ℝ) (T : ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < mult y

lemma mult_pos_iff (y : ℝ) : 0 < mult y ↔ riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0 := by
  have h := AM110Seed.ord_pos_iff y
  change 0 < mult y ↔ _ at h
  rw [h, AnalyticNumberTheory.RiemannZeta.mem_criticalStripZeros]
  constructor
  · rintro ⟨hz, _, _⟩; exact hz
  · intro hz
    refine ⟨hz, ?_, ?_⟩
    · simp [AM110Seed.critPt]
    · simp [AM110Seed.critPt]; norm_num

lemma mass_explicit (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : complete Γ T) :
    |mass Γ - ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
      0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZbound⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hsum : mass Γ = ((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
    unfold mass multR
    rw [Nat.cast_sum]
    refine Finset.sum_nbij (fun y => ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hy0, hyT, hmy⟩ := (hΓ y).mp hy
      rw [hZmem]
      refine ⟨?_, ?_, ?_, ?_, (mult_pos_iff y).mp hmy⟩
      · simp
      · simp; norm_num
      · simp [hy0]
      · simp [hyT]
    · intro y₁ _ y₂ _ heq
      have him := congr_arg Complex.im heq
      simpa using him
    · intro ρ hρ
      rw [Finset.mem_coe, hZmem] at hρ
      obtain ⟨hre0, hre1, him0, himT, hzero⟩ := hρ
      have hre : ρ.re = 1 / 2 := by
        refine hRH ρ hzero ?_ ?_
        · rintro ⟨n, rfl⟩
          simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
            Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat,
            Complex.add_im, Complex.natCast_im, Complex.one_im] at hre0
          linarith
        · intro heq
          rw [heq, Complex.one_re] at hre1
          linarith
      have hρeq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by
        apply Complex.ext
        · simp [hre]
        · simp
      refine ⟨ρ.im, ?_, hρeq⟩
      rw [Finset.mem_coe, hΓ]
      exact ⟨him0, himT, (mult_pos_iff ρ.im).mpr (by rwa [hρeq])⟩
    · intro y _
      rfl
  rw [hsum]
  exact hZbound

lemma complete_filter_le {Y : Finset ℝ} {T₀ T : ℝ} (hY : complete Y T₀) (hT : T ≤ T₀) :
    complete (Y.filter (fun y => y ≤ T)) T := by
  intro y
  rw [Finset.mem_filter, hY]
  constructor
  · rintro ⟨⟨hy0, _, hm⟩, hyT⟩; exact ⟨hy0, hyT, hm⟩
  · rintro ⟨hy0, hyT, hm⟩; exact ⟨⟨hy0, hyT.trans hT, hm⟩, hyT⟩

lemma mass_Ioc_eq_sub {Y : Finset ℝ} {a b : ℝ} (hab : a ≤ b) :
    mass (Y.filter (fun y => a < y ∧ y ≤ b)) =
      mass (Y.filter (fun y => y ≤ b)) - mass (Y.filter (fun y => y ≤ a)) := by
  have hunion : Y.filter (fun y => y ≤ b) =
      Y.filter (fun y => y ≤ a) ∪ Y.filter (fun y => a < y ∧ y ≤ b) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyb⟩
      by_cases hya : y ≤ a
      · exact Or.inl ⟨hy, hya⟩
      · exact Or.inr ⟨hy, lt_of_not_ge hya, hyb⟩
    · rintro (⟨hy, hya⟩ | ⟨hy, _, hyb⟩)
      · exact ⟨hy, hya.trans hab⟩
      · exact ⟨hy, hyb⟩
  have hdisj : Disjoint (Y.filter (fun y => y ≤ a)) (Y.filter (fun y => a < y ∧ y ≤ b)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter] at h1 h2
    linarith
  have hadd : mass (Y.filter (fun y => y ≤ b)) =
      mass (Y.filter (fun y => y ≤ a)) + mass (Y.filter (fun y => a < y ∧ y ≤ b)) := by
    unfold mass
    rw [hunion, Finset.sum_union hdisj]
  linarith

lemma log_two_pi_exp_bounds :
    2 < Real.log (2 * Real.pi * Real.exp 1) ∧ Real.log (2 * Real.pi * Real.exp 1) < 4 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  constructor
  · have h1 : Real.exp 2 < 2 * Real.pi * Real.exp 1 := by
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hexp2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log (2 * Real.pi * Real.exp 1) := Real.log_lt_log (Real.exp_pos 2) h1
  · have h1 : 2 * Real.pi * Real.exp 1 < Real.exp 4 := by
      have h4 : (2 : ℝ) ^ 4 < Real.exp 4 := by
        have h2e : (2 : ℝ) < Real.exp 1 := he2
        have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by
          gcongr
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
      have hexp4 : (24 : ℝ) < Real.exp 4 := by
        have he27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
        linarith [show (24 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
      nlinarith
    calc Real.log (2 * Real.pi * Real.exp 1) < Real.log (Real.exp 4) :=
          Real.log_lt_log (by positivity) h1
      _ = 4 := Real.log_exp 4

lemma two_pow_ge_100 {j : ℕ} (hj : 100 ≤ j) : (100 : ℝ) ≤ (2 : ℝ) ^ j := by
  have h1 : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num]

lemma log_mul_abs_le_one {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) : |t * Real.log t| ≤ 1 := by
  have hln_le : Real.log t ≤ 0 := Real.log_nonpos (by linarith) ht2
  have hln_ge : -1 ≤ Real.log t := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at h1
    have h2 : 1 / t ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  rw [abs_le]
  constructor <;> nlinarith

lemma mass_subinterval_approx (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    {α β : ℝ} (hα : 1 / 2 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    |mass (Y.filter (fun y => α * (2 : ℝ) ^ j < y ∧ y ≤ β * (2 : ℝ) ^ j)) -
      ((β - α) * Real.log 2 / (2 * Real.pi)) * (2 : ℝ) ^ j * (j : ℝ)| ≤ 2 * (2 : ℝ) ^ j := by
  have hjR : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2j_ge : (j : ℝ) ^ 5 ≤ (2 : ℝ) ^ j := pow_five_le_two_pow j (by omega)
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hXge : (100 : ℝ) ≤ (2 : ℝ) ^ j := two_pow_ge_100 hj
  have ha3 : 3 ≤ α * (2 : ℝ) ^ j := by nlinarith only [hα, hXge]
  have hb3 : 3 ≤ β * (2 : ℝ) ^ j := by nlinarith only [hα, hαβ, hXge]
  have hbT₀ : β * (2 : ℝ) ^ j ≤ T₀ := by nlinarith only [hβ, h2j, hXpos]
  have haT₀ : α * (2 : ℝ) ^ j ≤ T₀ := by nlinarith only [hαβ, hβ, h2j, hXpos]
  have hEa := mass_explicit hRH ha3 (complete_filter_le hY haT₀)
  have hEb := mass_explicit hRH hb3 (complete_filter_le hY hbT₀)
  rw [mass_Ioc_eq_sub (by nlinarith only [hαβ, hXpos])]
  set X := (2 : ℝ) ^ j
  set κ := Real.log (2 * Real.pi * Real.exp 1)
  have hκ := log_two_pi_exp_bounds
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlogX : Real.log X = (j : ℝ) * Real.log 2 := by
    simp only [X, Real.log_pow]
  have hloga : Real.log (α * X / (2 * Real.pi * Real.exp 1)) =
      Real.log α + (j : ℝ) * Real.log 2 - κ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by linarith only [hα]) hXpos.ne', hlogX]
  have hlogb : Real.log (β * X / (2 * Real.pi * Real.exp 1)) =
      Real.log β + (j : ℝ) * Real.log 2 - κ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by linarith only [hα, hαβ]) hXpos.ne', hlogX]
  have hmain :
      ((β * X / (2 * Real.pi)) * Real.log (β * X / (2 * Real.pi * Real.exp 1)) + 7 / 8) -
      ((α * X / (2 * Real.pi)) * Real.log (α * X / (2 * Real.pi * Real.exp 1)) + 7 / 8) -
      ((β - α) * Real.log 2 / (2 * Real.pi)) * X * (j : ℝ) =
      (X / (2 * Real.pi)) * (β * Real.log β - α * Real.log α - (β - α) * κ) := by
    rw [hloga, hlogb]
    ring
  have hrem1 : |(X / (2 * Real.pi)) * (β * Real.log β - α * Real.log α - (β - α) * κ)| ≤ X := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < X / (2 * Real.pi))]
    have htri : |β * Real.log β - α * Real.log α - (β - α) * κ| ≤ 6 := by
      have h1 := log_mul_abs_le_one (by linarith only [hα, hαβ]) hβ
      have h2 := log_mul_abs_le_one hα (by linarith only [hαβ, hβ])
      have h3 : |(β - α) * κ| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hαβ]), abs_of_pos (by linarith only [hκ.1])]
        nlinarith only [hα, hαβ, hβ, hκ.2]
      calc |β * Real.log β - α * Real.log α - (β - α) * κ|
          ≤ |β * Real.log β - α * Real.log α| + |(β - α) * κ| := abs_sub _ _
        _ ≤ |β * Real.log β| + |α * Real.log α| + |(β - α) * κ| := by
            linarith only [abs_sub (β * Real.log β) (α * Real.log α)]
        _ ≤ 1 + 1 + 4 := by linarith only [h1, h2, h3]
        _ = 6 := by norm_num
    have h6 : X / (2 * Real.pi) * 6 ≤ X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hpi3, hXpos]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans h6
  have hrem2 : 0.2 * Real.log (β * X) + 5 + (0.2 * Real.log (α * X) + 5) ≤ X := by
    have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hlb : Real.log (β * X) ≤ (j : ℝ) := by
      calc Real.log (β * X) ≤ Real.log X := Real.log_le_log (by positivity) (by nlinarith only [hβ, hXpos])
        _ = (j : ℝ) * Real.log 2 := hlogX
        _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (by linarith only [hjR])
        _ = (j : ℝ) := mul_one _
    have hla : Real.log (α * X) ≤ (j : ℝ) := by
      calc Real.log (α * X) ≤ Real.log X := Real.log_le_log (by positivity) (by nlinarith only [hαβ, hβ, hXpos])
        _ = (j : ℝ) * Real.log 2 := hlogX
        _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (by linarith only [hjR])
        _ = (j : ℝ) := mul_one _
    have hj_le_X : (j : ℝ) ≤ X := by
      have hj4 : (1 : ℝ) ≤ (j : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hjR])
      have hj5' : (j : ℝ) ≤ (j : ℝ) ^ 5 := by
        calc (j : ℝ) = (j : ℝ) * 1 := (mul_one _).symm
          _ ≤ (j : ℝ) * (j : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hj4 (by linarith only [hjR])
          _ = (j : ℝ) ^ 5 := by ring
      linarith only [hj5', h2j_ge]
    linarith only [hlb, hla, hj_le_X, hXge]
  set mb := mass (Y.filter (fun y => y ≤ β * X))
  set ma := mass (Y.filter (fun y => y ≤ α * X))
  set Mb := (β * X / (2 * Real.pi)) * Real.log (β * X / (2 * Real.pi * Real.exp 1)) + 7 / 8
  set Ma := (α * X / (2 * Real.pi)) * Real.log (α * X / (2 * Real.pi * Real.exp 1)) + 7 / 8
  set rem := (X / (2 * Real.pi)) * (β * Real.log β - α * Real.log α - (β - α) * κ)
  have hdecomp : mb - ma - ((β - α) * Real.log 2 / (2 * Real.pi)) * X * (j : ℝ) =
      (mb - Mb) - (ma - Ma) + rem := by linarith only [hmain]
  rw [hdecomp]
  have h1 : |(mb - Mb) - (ma - Ma) + rem| ≤ |(mb - Mb) - (ma - Ma)| + |rem| := abs_add_le _ _
  have h2 : |(mb - Mb) - (ma - Ma)| ≤ |mb - Mb| + |ma - Ma| := abs_sub _ _
  change |mb - Mb| ≤ 0.2 * Real.log (β * X) + 5 at hEb
  change |ma - Ma| ≤ 0.2 * Real.log (α * X) + 5 at hEa
  change |rem| ≤ X at hrem1
  linarith only [h1, h2, hEa, hEb, hrem1, hrem2]

lemma mass_unit_interval_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ j) :
    mass (Y.filter (fun y => ((k : ℝ) - 1) < y ∧ y ≤ (k : ℝ))) ≤ 2 * (j : ℝ) := by
  have hjR : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2j_ge : (j : ℝ) ^ 5 ≤ (2 : ℝ) ^ j := pow_five_le_two_pow j (by omega)
  have hj5 : (100 : ℝ) ^ 5 ≤ (j : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hjR 5
  have h3T₀ : (3 : ℝ) ≤ T₀ := by linarith [show (3 : ℝ) ≤ (100 : ℝ) ^ 5 by norm_num]
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hk2
  have hkT₀ : (k : ℝ) ≤ T₀ := hk_le.trans h2j
  by_cases hk4 : k ≤ 3
  · have hsub : Y.filter (fun y => ((k : ℝ) - 1) < y ∧ y ≤ (k : ℝ)) ⊆
        Y.filter (fun y => y ≤ 3) := by
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk4
      exact ⟨hy.1, hy.2.2.trans hk3⟩
    have hE3 := mass_explicit hRH (le_refl 3) (complete_filter_le hY h3T₀)
    have h3_bound : ((3 : ℝ) / (2 * Real.pi)) * Real.log (3 / (2 * Real.pi * Real.exp 1)) + 7 / 8 ≤ 2 := by
      have hneg : Real.log (3 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        have hpi := Real.pi_gt_three
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        nlinarith
      have hpos : (0 : ℝ) ≤ 3 / (2 * Real.pi) := by positivity
      nlinarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc mass (Y.filter (fun y => ((k : ℝ) - 1) < y ∧ y ≤ (k : ℝ)))
        ≤ mass (Y.filter (fun y => y ≤ 3)) := mass_mono hsub
      _ ≤ 2 + (0.2 * Real.log 3 + 5) := by linarith [(abs_le.mp hE3).2]
      _ ≤ 2 * (j : ℝ) := by linarith
  · have hk4' : 4 ≤ k := by omega
    have ha3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4'
      linarith
    have hb3 : (3 : ℝ) ≤ (k : ℝ) := by linarith
    have haT₀ : (k : ℝ) - 1 ≤ T₀ := by linarith
    have hEa := mass_explicit hRH ha3 (complete_filter_le hY haT₀)
    have hEb := mass_explicit hRH hb3 (complete_filter_le hY hkT₀)
    rw [mass_Ioc_eq_sub (by linarith)]
    set κ := Real.log (2 * Real.pi * Real.exp 1)
    have hκ := log_two_pi_exp_bounds
    have hlogk : Real.log (k : ℝ) ≤ (j : ℝ) := by
      calc Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log (by linarith) hk_le
        _ = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
        _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by linarith)
        _ = (j : ℝ) := mul_one _
    have hlogkm1 : Real.log ((k : ℝ) - 1) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hstep : (k : ℝ) * Real.log (k : ℝ) - ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) ≤
        Real.log (k : ℝ) + 1 := by
      have hdiv : Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k : ℝ) - 1) by positivity)
        have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
          field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]
          ring
        linarith
      rw [Real.log_div (by linarith) (by linarith)] at hdiv
      have hmul : ((k : ℝ) - 1) * (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ (k : ℝ) - 1)
        rwa [mul_one_div_cancel (by linarith : (k : ℝ) - 1 ≠ 0)] at this
      linarith
    have hmain :
        (((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / (2 * Real.pi * Real.exp 1)) + 7 / 8) -
        ((((k : ℝ) - 1) / (2 * Real.pi)) * Real.log (((k : ℝ) - 1) / (2 * Real.pi * Real.exp 1)) + 7 / 8) ≤
        (Real.log (k : ℝ) + 1) / (2 * Real.pi) := by
      rw [Real.log_div (by linarith) (by positivity), Real.log_div (by linarith) (by positivity)]
      have hpi : 0 < 2 * Real.pi := by positivity
      have hrew :
          ((k : ℝ) / (2 * Real.pi)) * (Real.log (k : ℝ) - κ) + 7 / 8 -
          ((((k : ℝ) - 1) / (2 * Real.pi)) * (Real.log ((k : ℝ) - 1) - κ) + 7 / 8) =
          ((k : ℝ) * Real.log (k : ℝ) - ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) - κ) / (2 * Real.pi) := by
        ring
      rw [hrew]
      apply div_le_div_of_nonneg_right _ hpi.le
      linarith [hκ.1]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hmain2 : (Real.log (k : ℝ) + 1) / (2 * Real.pi) ≤ Real.log (k : ℝ) + 1 := by
      have hnn : 0 ≤ Real.log (k : ℝ) + 1 := by
        have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
        linarith
      exact div_le_self hnn (by linarith)
    linarith [(abs_le.mp hEb).2, (abs_le.mp hEa).1]

lemma mass_le_two_pow_mul (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀) :
    mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ j)) ≤ (2 : ℝ) ^ j * (j : ℝ) := by
  have hjR : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2j_ge : (j : ℝ) ^ 5 ≤ (2 : ℝ) ^ j := pow_five_le_two_pow j (by omega)
  have hj5 : (100 : ℝ) ^ 5 ≤ (j : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hjR 5
  have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ j := by linarith [show (3 : ℝ) ≤ (100 : ℝ) ^ 5 by norm_num]
  have hE := mass_explicit hRH h3 (complete_filter_le hY h2j)
  have hlog : Real.log ((2 : ℝ) ^ j / (2 * Real.pi * Real.exp 1)) ≤ (j : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    have hκ := log_two_pi_exp_bounds
    have hl2 := Real.log_two_lt_d9
    nlinarith
  have hlog2 : Real.log ((2 : ℝ) ^ j) ≤ (j : ℝ) := by
    rw [Real.log_pow]
    nlinarith [Real.log_two_lt_d9]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : ((2 : ℝ) ^ j / (2 * Real.pi)) * Real.log ((2 : ℝ) ^ j / (2 * Real.pi * Real.exp 1)) ≤
      (2 : ℝ) ^ j * (j : ℝ) / 6 := by
    have hdiv : (2 : ℝ) ^ j / (2 * Real.pi) ≤ (2 : ℝ) ^ j / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    calc ((2 : ℝ) ^ j / (2 * Real.pi)) * Real.log ((2 : ℝ) ^ j / (2 * Real.pi * Real.exp 1))
        ≤ ((2 : ℝ) ^ j / (2 * Real.pi)) * (j : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ ((2 : ℝ) ^ j / 6) * (j : ℝ) := mul_le_mul_of_nonneg_right hdiv (by linarith)
      _ = (2 : ℝ) ^ j * (j : ℝ) / 6 := by ring
  have h2j_j : (100 : ℝ) * (j : ℝ) ≤ (2 : ℝ) ^ j * (j : ℝ) := by nlinarith
  linarith [(abs_le.mp hE).2]

lemma ceil_mem_Icc {y : ℝ} {N : ℕ} (hy0 : 0 < y) (hyN : y ≤ (N : ℝ)) :
    ⌈y⌉₊ ∈ Finset.Icc 1 N := by
  simp only [Finset.mem_Icc]
  exact ⟨Nat.ceil_pos.mpr hy0, Nat.ceil_le.mpr hyN⟩

lemma ceil_interval_iff {y : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ⌈y⌉₊ = k ↔ ((k : ℝ) - 1) < y ∧ y ≤ (k : ℝ) := by
  constructor
  · intro h
    constructor
    · have hlt : (k - 1 : ℕ) < ⌈y⌉₊ := by omega
      have h1 := Nat.lt_ceil.mp hlt
      rw [Nat.cast_sub hk, Nat.cast_one] at h1
      exact h1
    · rw [← h]
      exact Nat.le_ceil y
  · rintro ⟨h1, h2⟩
    have hle : ⌈y⌉₊ ≤ k := Nat.ceil_le.mpr h2
    have hgt : k - 1 < ⌈y⌉₊ := by
      apply Nat.lt_ceil.mpr
      rw [Nat.cast_sub hk, Nat.cast_one]
      exact h1
    omega

lemma sum_W_row_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    {y : ℝ} (hy0 : 0 < y) (hy2j : y ≤ (2 : ℝ) ^ j) :
    ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j), multR z * W (y - z) ≤ 80 * (j : ℝ) := by
  set S := Y.filter (fun z => z ≤ (2 : ℝ) ^ j)
  set N := 2 ^ j
  have hmaps : ∀ z ∈ S, ⌈z⌉₊ ∈ Finset.Icc 1 N := by
    intro z hz
    simp only [S, Finset.mem_filter] at hz
    have hz0 : 0 < z := ((hY z).mp hz.1).1
    exact ceil_mem_Icc hz0 (by simpa [N] using hz.2)
  set k := ⌈y⌉₊
  have hk : k ∈ Finset.Icc 1 N := ceil_mem_Icc hy0 (by simpa [N] using hy2j)
  have hky := (ceil_interval_iff (Finset.mem_Icc.mp hk).1).mp rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hper_r : ∀ r ∈ Finset.Icc 1 N,
      ∑ z ∈ S.filter (fun z => ⌈z⌉₊ = r), multR z * W (y - z) ≤
        (2 * (j : ℝ)) * (8 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ 2 ^ j := (Finset.mem_Icc.mp hr).2
    have hbound_z : ∀ z ∈ S.filter (fun z => ⌈z⌉₊ = r),
        W (y - z) ≤ 8 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      have hrz := (ceil_interval_iff hr1).mp hz.2
      apply W_le_eight_div_one_add_sq
      have habs : ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) = |(k : ℝ) - (r : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
        push_cast
        rfl
      rw [habs]
      rcases le_total (k : ℝ) (r : ℝ) with hkr | hrk
      · rw [abs_of_nonpos (sub_nonpos.mpr hkr)]
        have : z - y ≥ (r : ℝ) - (k : ℝ) - 1 := by linarith
        linarith [neg_le_abs (y - z)]
      · rw [abs_of_nonneg (sub_nonneg.mpr hrk)]
        have : y - z ≥ (k : ℝ) - (r : ℝ) - 1 := by linarith
        linarith [le_abs_self (y - z)]
    calc ∑ z ∈ S.filter (fun z => ⌈z⌉₊ = r), multR z * W (y - z)
        ≤ ∑ z ∈ S.filter (fun z => ⌈z⌉₊ = r),
            multR z * (8 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hbound_z z hz) (multR_nonneg z))
      _ = mass (S.filter (fun z => ⌈z⌉₊ = r)) *
            (8 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2)) := by
          rw [← Finset.sum_mul]; rfl
      _ ≤ (2 * (j : ℝ)) * (8 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : S.filter (fun z => ⌈z⌉₊ = r) ⊆
              Y.filter (fun z => ((r : ℝ) - 1) < z ∧ z ≤ (r : ℝ)) := by
            intro z hz
            simp only [S, Finset.mem_filter] at hz ⊢
            exact ⟨hz.1.1, (ceil_interval_iff hr1).mp hz.2⟩
          exact (mass_mono hsub).trans (mass_unit_interval_le hRH hY hj h2j hr1 hr2)
  calc ∑ r ∈ Finset.Icc 1 N, ∑ z ∈ S.filter (fun z => ⌈z⌉₊ = r), multR z * W (y - z)
      ≤ ∑ r ∈ Finset.Icc 1 N,
          (2 * (j : ℝ)) * (8 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hper_r
    _ = 16 * (j : ℝ) * ∑ r ∈ Finset.Icc 1 N,
          (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
    _ ≤ 16 * (j : ℝ) * 5 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsplit : Finset.Icc 1 N =
            insert k ((Finset.Icc 1 N).filter (fun r => r < k) ∪
                      (Finset.Icc 1 N).filter (fun r => k < r)) := by
          ext r
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk2 := (Finset.mem_Icc.mp hk).2
          omega
        have hnot : k ∉ (Finset.Icc 1 N).filter (fun r => r < k) ∪
            (Finset.Icc 1 N).filter (fun r => k < r) := by
          simp
        have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun r => r < k))
            ((Finset.Icc 1 N).filter (fun r => k < r)) := by
          rw [Finset.disjoint_left]
          intro r h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_union hdisj]
        have hleft : ∑ r ∈ (Finset.Icc 1 N).filter (fun r => r < k),
            (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) ≤ 3 / 2 := by
          let S1 := (Finset.Icc 1 N).filter (fun r => r < k)
          have heq : ∑ r ∈ S1, (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) =
              ∑ d ∈ S1.image (fun r => k - r), (1 : ℝ) / (1 + (d : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro r hr
              have hlt : r < k := (Finset.mem_filter.mp hr).2
              have hnat : Int.natAbs ((k : ℤ) - (r : ℤ)) = k - r := by omega
              rw [hnat]
            · intro a ha b hb hab
              have ha' : a < k := (Finset.mem_filter.mp ha).2
              have hb' : b < k := (Finset.mem_filter.mp hb).2
              dsimp only at hab
              omega
          have hsub : S1.image (fun r => k - r) ⊆ Finset.Icc 1 N := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
            have hr' := Finset.mem_filter.mp hr
            have hrI := Finset.mem_Icc.mp hr'.1
            have hkI := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [heq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (inv_one_add_sq_sum N)
        have hright : ∑ r ∈ (Finset.Icc 1 N).filter (fun r => k < r),
            (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) ≤ 3 / 2 := by
          let S2 := (Finset.Icc 1 N).filter (fun r => k < r)
          have heq : ∑ r ∈ S2, (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) =
              ∑ d ∈ S2.image (fun r => r - k), (1 : ℝ) / (1 + (d : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro r hr
              have hgt : k < r := (Finset.mem_filter.mp hr).2
              have hnat : Int.natAbs ((k : ℤ) - (r : ℤ)) = r - k := by omega
              rw [hnat]
            · intro a ha b hb hab
              have ha' : k < a := (Finset.mem_filter.mp ha).2
              have hb' : k < b := (Finset.mem_filter.mp hb).2
              dsimp only at hab
              omega
          have hsub : S2.image (fun r => r - k) ⊆ Finset.Icc 1 N := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
            have hr' := Finset.mem_filter.mp hr
            have hrI := Finset.mem_Icc.mp hr'.1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [heq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (inv_one_add_sq_sum N)
        have h0 : (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (k : ℤ)) : ℕ) : ℝ) ^ 2) = 1 := by simp
        linarith
    _ = 80 * (j : ℝ) := by ring

lemma sum_inv_one_add_sq_natAbs {k N : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) ≤ 5 := by
  have hkI := Finset.mem_Icc.mp hk
  have hsplit : Finset.Icc 1 N =
      insert k ((Finset.Icc 1 N).filter (fun r => r < k) ∪ (Finset.Icc 1 N).filter (fun r => k < r)) := by
    ext r; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
  have hnot : k ∉ (Finset.Icc 1 N).filter (fun r => r < k) ∪ (Finset.Icc 1 N).filter (fun r => k < r) := by simp
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun r => r < k)) ((Finset.Icc 1 N).filter (fun r => k < r)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_insert hnot, Finset.sum_union hdisj]
  have hleft : ∑ r ∈ (Finset.Icc 1 N).filter (fun r => r < k),
      (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) ≤ 3 / 2 := by
    let S1 := (Finset.Icc 1 N).filter (fun r => r < k)
    have heq : ∑ r ∈ S1, (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ S1.image (fun r => k - r), (1 : ℝ) / (1 + (d : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hlt : r < k := (Finset.mem_filter.mp hr).2
        have hnat : Int.natAbs ((k : ℤ) - (r : ℤ)) = k - r := by omega
        rw [hnat]
      · intro a ha b hb hab; dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hsub : S1.image (fun r => k - r) ⊆ Finset.Icc 1 N := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      have hr' := Finset.mem_filter.mp hr; have hrI := Finset.mem_Icc.mp hr'.1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [heq]; exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (inv_one_add_sq_sum N)
  have hright : ∑ r ∈ (Finset.Icc 1 N).filter (fun r => k < r),
      (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) ≤ 3 / 2 := by
    let S2 := (Finset.Icc 1 N).filter (fun r => k < r)
    have heq : ∑ r ∈ S2, (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ S2.image (fun r => r - k), (1 : ℝ) / (1 + (d : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hgt : k < r := (Finset.mem_filter.mp hr).2
        have hnat : Int.natAbs ((k : ℤ) - (r : ℤ)) = r - k := by omega
        rw [hnat]
      · intro a ha b hb hab; dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hsub : S2.image (fun r => r - k) ⊆ Finset.Icc 1 N := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      have hr' := Finset.mem_filter.mp hr; have hrI := Finset.mem_Icc.mp hr'.1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [heq]; exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (inv_one_add_sq_sum N)
  have h0 : (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (k : ℤ)) : ℕ) : ℝ) ^ 2) = 1 := by simp
  linarith

lemma sum_W_total_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀) :
    ∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ j),
      ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j), multR y * multR z * W (y - z) ≤
      80 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by
  set S := Y.filter (fun y => y ≤ (2 : ℝ) ^ j)
  calc ∑ y ∈ S, ∑ z ∈ S, multR y * multR z * W (y - z)
      = ∑ y ∈ S, multR y * ∑ z ∈ S, multR z * W (y - z) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
    _ ≤ ∑ y ∈ S, multR y * (80 * (j : ℝ)) := by
        refine Finset.sum_le_sum (fun y hy => ?_)
        have hy' := Finset.mem_filter.mp hy
        exact mul_le_mul_of_nonneg_left
          (sum_W_row_le hRH hY hj h2j ((hY y).mp hy'.1).1 hy'.2) (multR_nonneg y)
    _ = mass S * (80 * (j : ℝ)) := by rw [← Finset.sum_mul]; rfl
    _ ≤ ((2 : ℝ) ^ j * (j : ℝ)) * (80 * (j : ℝ)) :=
        mul_le_mul_of_nonneg_right (mass_le_two_pow_mul hRH hY hj h2j) (by positivity)
    _ = 80 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by ring

lemma cross_W_cut_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    {T : ℕ} (hT1 : 1 ≤ T) (hT2 : T ≤ 2 ^ j)
    {A B : Finset ℝ}
    (hA : A ⊆ Y.filter (fun y => y ≤ (T : ℝ)))
    (hB : B ⊆ Y.filter (fun z => (T : ℝ) < z ∧ z ≤ (2 : ℝ) ^ j)) :
    ∑ y ∈ A, ∑ z ∈ B, multR y * multR z * W (y - z) ≤ 64 * (j : ℝ) ^ 3 := by
  set N := 2 ^ j
  have hmapsA : ∀ y ∈ A, ⌈y⌉₊ ∈ Finset.Icc 1 T := by
    intro y hy
    have hy' := Finset.mem_filter.mp (hA hy)
    exact ceil_mem_Icc ((hY y).mp hy'.1).1 hy'.2
  have hmapsB : ∀ z ∈ B, ⌈z⌉₊ ∈ Finset.Icc (T + 1) N := by
    intro z hz
    have hz' := Finset.mem_filter.mp (hB hz)
    simp only [Finset.mem_Icc]
    refine ⟨?_, Nat.ceil_le.mpr (by simpa [N] using hz'.2.2)⟩
    have : T < ⌈z⌉₊ := Nat.lt_ceil.mpr hz'.2.1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmapsA]
  have hstep1 : ∀ k ∈ Finset.Icc 1 T,
      ∑ y ∈ A.filter (fun y => ⌈y⌉₊ = k), ∑ z ∈ B, multR y * multR z * W (y - z) ≤
        ∑ r ∈ Finset.Icc (T + 1) N, (4 * (j : ℝ) ^ 2) * (8 / ((r - k : ℕ) : ℝ) ^ 2) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hmapsB]
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrI := Finset.mem_Icc.mp hr
    have hkr : k < r := by omega
    have hpair : ∀ z ∈ B.filter (fun z => ⌈z⌉₊ = r), ∀ y ∈ A.filter (fun y => ⌈y⌉₊ = k),
        W (y - z) ≤ 8 / ((r - k : ℕ) : ℝ) ^ 2 := by
      intro z hz y hy
      have hrz := (ceil_interval_iff (by omega : 1 ≤ r)).mp (Finset.mem_filter.mp hz).2
      have hky := (ceil_interval_iff hkI.1).mp (Finset.mem_filter.mp hy).2
      apply W_le_eight_div_sq
      · exact_mod_cast (show 1 ≤ r - k by omega)
      · have hcast : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hkr.le
        rw [hcast]
        have : z - y ≥ (r : ℝ) - (k : ℝ) - 1 := by linarith
        linarith [neg_le_abs (y - z)]
    have hAk : mass (A.filter (fun y => ⌈y⌉₊ = k)) ≤ 2 * (j : ℝ) := by
      have hsub : A.filter (fun y => ⌈y⌉₊ = k) ⊆ Y.filter (fun y => ((k : ℝ) - 1) < y ∧ y ≤ (k : ℝ)) := by
        intro y hy
        have hyf := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hA hyf.1)).1, (ceil_interval_iff hkI.1).mp hyf.2⟩
      exact (mass_mono hsub).trans (mass_unit_interval_le hRH hY hj h2j hkI.1 (hkI.2.trans hT2))
    have hBr : mass (B.filter (fun z => ⌈z⌉₊ = r)) ≤ 2 * (j : ℝ) := by
      have hsub : B.filter (fun z => ⌈z⌉₊ = r) ⊆ Y.filter (fun z => ((r : ℝ) - 1) < z ∧ z ≤ (r : ℝ)) := by
        intro z hz
        have hzf := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hB hzf.1)).1, (ceil_interval_iff (by omega)).mp hzf.2⟩
      exact (mass_mono hsub).trans (mass_unit_interval_le hRH hY hj h2j (by omega) hrI.2)
    calc ∑ z ∈ B.filter (fun z => ⌈z⌉₊ = r), ∑ y ∈ A.filter (fun y => ⌈y⌉₊ = k),
            multR y * multR z * W (y - z)
        ≤ ∑ z ∈ B.filter (fun z => ⌈z⌉₊ = r), ∑ y ∈ A.filter (fun y => ⌈y⌉₊ = k),
            multR y * multR z * (8 / ((r - k : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun z hz => Finset.sum_le_sum (fun y hy => ?_))
          exact mul_le_mul_of_nonneg_left (hpair z hz y hy) (mul_nonneg (multR_nonneg y) (multR_nonneg z))
      _ = mass (A.filter (fun y => ⌈y⌉₊ = k)) * mass (B.filter (fun z => ⌈z⌉₊ = r)) *
            (8 / ((r - k : ℕ) : ℝ) ^ 2) := by
          unfold mass
          simp_rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ (2 * (j : ℝ)) * (2 * (j : ℝ)) * (8 / ((r - k : ℕ) : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hAk hBr (mass_nonneg _) (by positivity)
      _ = (4 * (j : ℝ) ^ 2) * (8 / ((r - k : ℕ) : ℝ) ^ 2) := by ring
  have hsum_kr : ∑ k ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc (T + 1) N, (1 : ℝ) / ((r - k : ℕ) : ℝ) ^ 2 ≤
      (j : ℝ) + 1 := by
    rw [← Finset.sum_product']
    set P := Finset.Icc 1 T ×ˢ Finset.Icc (T + 1) N
    have hmapsP : ∀ p ∈ P, p.2 - p.1 ∈ Finset.Icc 1 N := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1' := Finset.mem_Icc.mp h1; have h2' := Finset.mem_Icc.mp h2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmapsP]
    calc ∑ d ∈ Finset.Icc 1 N, ∑ p ∈ P.filter (fun p => p.2 - p.1 = d), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hconst : ∑ p ∈ P.filter (fun p => p.2 - p.1 = d), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ^ 2 =
              ((P.filter (fun p => p.2 - p.1 = d)).card : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
          have hcard : (P.filter (fun p => p.2 - p.1 = d)).card ≤ d := by
            have hinj : (P.filter (fun p => p.2 - p.1 = d)).card =
                ((P.filter (fun p => p.2 - p.1 = d)).image Prod.snd).card := by
              rw [Finset.card_image_of_injOn]
              intro p hp q hq heq
              have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
              have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
              have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
              have hq1 := Finset.mem_Icc.mp (Finset.mem_product.mp hq'.1).1
              have hq2 := Finset.mem_Icc.mp (Finset.mem_product.mp hq'.1).2
              exact Prod.ext (by omega) heq
            have hsub : (P.filter (fun p => p.2 - p.1 = d)).image Prod.snd ⊆ Finset.Icc (T + 1) (T + d) := by
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
              have hp' := Finset.mem_filter.mp hp
              have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
              have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
              exact Finset.mem_Icc.mpr ⟨hp2.1, by omega⟩
            calc (P.filter (fun p => p.2 - p.1 = d)).card
                = ((P.filter (fun p => p.2 - p.1 = d)).image Prod.snd).card := hinj
              _ ≤ (Finset.Icc (T + 1) (T + d)).card := Finset.card_le_card hsub
              _ = d := by rw [Nat.card_Icc]; omega
          rw [hconst]
          have hdR : (0 : ℝ) < (d : ℝ) := by positivity
          have hcardR : ((P.filter (fun p => p.2 - p.1 = d)).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard
          calc ((P.filter (fun p => p.2 - p.1 = d)).card : ℝ) * (1 / (d : ℝ) ^ 2)
              ≤ (d : ℝ) * (1 / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = 1 / (d : ℝ) := by field_simp [hdR.ne']
      _ ≤ (j : ℝ) + 1 := harmonic_two_pow j
  calc ∑ k ∈ Finset.Icc 1 T, ∑ y ∈ A.filter (fun y => ⌈y⌉₊ = k), ∑ z ∈ B, multR y * multR z * W (y - z)
      ≤ ∑ k ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc (T + 1) N, (4 * (j : ℝ) ^ 2) * (8 / ((r - k : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hstep1
    _ = 32 * (j : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc (T + 1) N,
          (1 : ℝ) / ((r - k : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
    _ ≤ 32 * (j : ℝ) ^ 2 * ((j : ℝ) + 1) := mul_le_mul_of_nonneg_left hsum_kr (by positivity)
    _ ≤ 64 * (j : ℝ) ^ 3 := by
        have hjR : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        nlinarith

def nearInt (y : ℝ) : ℕ := ⌊y + 1 / 2⌋₊

def inCollar (L y : ℝ) : Prop := |y - (nearInt y : ℝ)| ≤ 28 / L

lemma nearInt_dist_le {y : ℝ} (hy : 0 < y) (m : ℕ) :
    |y - (nearInt y : ℝ)| ≤ |y - (m : ℝ)| := by
  have h1 : (nearInt y : ℝ) ≤ y + 1 / 2 := Nat.floor_le (by linarith)
  have h2 : y + 1 / 2 < (nearInt y : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs : |y - (nearInt y : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hm : m = nearInt y
  · rw [hm]
  · have hsep : |(nearInt y : ℝ) - (m : ℝ)| ≥ 1 := by
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have : (m : ℝ) + 1 ≤ (nearInt y : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (nearInt y : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]; linarith
    have htri : |(nearInt y : ℝ) - (m : ℝ)| ≤ |y - (nearInt y : ℝ)| + |y - (m : ℝ)| := by
      calc |(nearInt y : ℝ) - (m : ℝ)|
          = |(y - (m : ℝ)) - (y - (nearInt y : ℝ))| := by ring_nf
        _ ≤ |y - (m : ℝ)| + |y - (nearInt y : ℝ)| := abs_sub _ _
        _ = |y - (nearInt y : ℝ)| + |y - (m : ℝ)| := add_comm _ _
    linarith

lemma nearInt_mem_Icc {y : ℝ} {j : ℕ} (hj : 2 ≤ j)
    (hy1 : (2 : ℝ) ^ j / 2 < y) (hy2 : y ≤ (2 : ℝ) ^ j) :
    nearInt y ∈ Finset.Icc 1 (2 ^ j) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j / 2 := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  simp only [Finset.mem_Icc, nearInt]
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt := Nat.lt_floor_add_one (y + 1 / 2)
      rw [h0, Nat.cast_zero, zero_add] at hlt
      linarith)
  · have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by simp
    have hlt : y + 1 / 2 < ((2 ^ j : ℕ) : ℝ) + 1 := by rw [hcast]; linarith
    have hfl := (Nat.floor_lt (by linarith : 0 ≤ y + 1 / 2)).mpr (by exact_mod_cast hlt)
    omega

lemma collar_sq_sum_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 100 * (j : ℝ) ≤ L)
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ j),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ j)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ j)))
    {C : Finset ℝ}
    (hCsub : C ⊆ Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j))
    (hCcol : ∀ y ∈ C, inCollar L y) :
    ∑ k ∈ Finset.Icc 1 (2 ^ j), (mass (C.filter (fun y => nearInt y = k))) ^ 2 ≤
      2 * P₀ * (2 : ℝ) ^ j * (j : ℝ) := by
  set S := Y.filter (fun y => y ≤ (2 : ℝ) ^ j)
  have hLpos : 0 < L := by
    have : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hD_le : 56 / L ≤ 2 := by
    rw [div_le_iff₀ hLpos]
    have : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hCS : C ⊆ S := by
    intro y hy
    have hy' := Finset.mem_filter.mp (hCsub hy)
    exact Finset.mem_filter.mpr ⟨hy'.1, hy'.2.2⟩
  have hmapsC : ∀ y ∈ C, nearInt y ∈ Finset.Icc 1 (2 ^ j) := by
    intro y hy
    have hy' := Finset.mem_filter.mp (hCsub hy)
    exact nearInt_mem_Icc (by omega) hy'.2.1 hy'.2.2
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (2 ^ j), (mass (C.filter (fun y => nearInt y = k))) ^ 2 =
      ∑ y ∈ C, ∑ z ∈ C, if nearInt y = nearInt z then multR y * multR z else 0 := by
    have hfib : ∑ y ∈ C, ∑ z ∈ C, (if nearInt y = nearInt z then multR y * multR z else 0) =
        ∑ k ∈ Finset.Icc 1 (2 ^ j),
          ∑ y ∈ C.filter (fun y => nearInt y = k),
            ∑ z ∈ C, if nearInt y = nearInt z then multR y * multR z else 0 :=
      (Finset.sum_fiberwise_of_maps_to hmapsC _).symm
    rw [hfib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hsq : (mass (C.filter (fun y => nearInt y = k))) ^ 2 =
        ∑ y ∈ C.filter (fun y => nearInt y = k),
          ∑ z ∈ C.filter (fun z => nearInt z = k), multR y * multR z := by
      rw [sq, mass, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y _ => by rw [Finset.mul_sum])
    rw [hsq]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyk : nearInt y = k := (Finset.mem_filter.mp hy).2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [hyk]
    by_cases hzk : nearInt z = k
    · simp [hzk]
    · simp [hzk, Ne.symm hzk]
  have hle_pairs : ∑ y ∈ C, ∑ z ∈ C, (if nearInt y = nearInt z then multR y * multR z else 0) ≤
      ∑ y ∈ S, ∑ z ∈ S, if |y - z| ≤ 56 / L then multR y * multR z else 0 := by
    have h1 : ∑ y ∈ C, ∑ z ∈ C, (if nearInt y = nearInt z then multR y * multR z else 0) ≤
        ∑ y ∈ C, ∑ z ∈ C, (if |y - z| ≤ 56 / L then multR y * multR z else 0) := by
      refine Finset.sum_le_sum (fun y hy => Finset.sum_le_sum (fun z hz => ?_))
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have hcy := hCcol y hy; have hcz := hCcol z hz
        unfold inCollar at hcy hcz
        rw [h1] at hcy
        calc |y - z| = |(y - (nearInt z : ℝ)) - (z - (nearInt z : ℝ))| := by ring_nf
          _ ≤ |y - (nearInt z : ℝ)| + |z - (nearInt z : ℝ)| := abs_sub _ _
          _ ≤ 28 / L + 28 / L := add_le_add hcy hcz
          _ = 56 / L := by ring
      · exact mul_nonneg (multR_nonneg y) (multR_nonneg z)
      · exact le_rfl
    have h2 : ∑ y ∈ C, ∑ z ∈ C, (if |y - z| ≤ 56 / L then multR y * multR z else 0) ≤
        ∑ y ∈ S, ∑ z ∈ S, (if |y - z| ≤ 56 / L then multR y * multR z else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hCS (fun y _ _ =>
        Finset.sum_nonneg (fun z _ => by split_ifs; exact mul_nonneg (multR_nonneg _) (multR_nonneg _); exact le_rfl)) |>.trans' ?_
      refine Finset.sum_le_sum (fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hCS
        (fun z _ _ => by split_ifs; exact mul_nonneg (multR_nonneg _) (multR_nonneg _); exact le_rfl))
    exact h1.trans h2
  have hAm' := hAm (56 / L) (by positivity) hD_le
  have hlog : 56 / L * Real.log ((2 : ℝ) ^ j) ≤ 1 := by
    rw [Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) := by nlinarith
    have h3 : 56 / L * ((j : ℝ) * Real.log 2) ≤ 56 / L * (j : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 56 / L * (j : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hLpos]
      linarith
    linarith
  have hmass := mass_le_two_pow_mul hRH hY hj h2j
  calc ∑ k ∈ Finset.Icc 1 (2 ^ j), (mass (C.filter (fun y => nearInt y = k))) ^ 2
      = ∑ y ∈ C, ∑ z ∈ C, if nearInt y = nearInt z then multR y * multR z else 0 := hsum_eq
    _ ≤ P₀ * (1 + 56 / L * Real.log ((2 : ℝ) ^ j)) * mass S := hle_pairs.trans hAm'
    _ ≤ P₀ * 2 * ((2 : ℝ) ^ j * (j : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hP₀.le) hmass (mass_nonneg _) (by positivity)
    _ = 2 * P₀ * (2 : ℝ) ^ j * (j : ℝ) := by ring

lemma collar_mass_sq_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 100 * (j : ℝ) ≤ L)
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ j),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ j)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ j)))
    {C : Finset ℝ}
    (hCsub : C ⊆ Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j))
    (hCcol : ∀ y ∈ C, inCollar L y) :
    (mass C) ^ 2 ≤ 2 * P₀ * ((2 : ℝ) ^ j) ^ 2 * (j : ℝ) := by
  have hmapsC : ∀ y ∈ C, nearInt y ∈ Finset.Icc 1 (2 ^ j) := by
    intro y hy
    have hy' := Finset.mem_filter.mp (hCsub hy)
    exact nearInt_mem_Icc (by omega) hy'.2.1 hy'.2.2
  have hsum : mass C = ∑ k ∈ Finset.Icc 1 (2 ^ j), mass (C.filter (fun y => nearInt y = k)) :=
    (Finset.sum_fiberwise_of_maps_to hmapsC multR).symm
  rw [hsum]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 (2 ^ j))
    (f := fun k => mass (C.filter (fun y => nearInt y = k)))
  have hcard : ((Finset.Icc 1 (2 ^ j)).card : ℝ) = (2 : ℝ) ^ j := by
    rw [Nat.card_Icc]; simp
  rw [hcard] at hcs
  have hsq := collar_sq_sum_le hRH hY hj h2j hP₀ hL hAm hCsub hCcol
  calc (∑ k ∈ Finset.Icc 1 (2 ^ j), mass (C.filter (fun y => nearInt y = k))) ^ 2
      ≤ (2 : ℝ) ^ j * ∑ k ∈ Finset.Icc 1 (2 ^ j), (mass (C.filter (fun y => nearInt y = k))) ^ 2 := hcs
    _ ≤ (2 : ℝ) ^ j * (2 * P₀ * (2 : ℝ) ^ j * (j : ℝ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * P₀ * ((2 : ℝ) ^ j) ^ 2 * (j : ℝ) := by ring

lemma collar_P_on_le (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ P₀ L : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hP₀ : 0 < P₀) (hL : 100 * (j : ℝ) ≤ L)
    (hAm : ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ (2 : ℝ) ^ j),
        ∑ z ∈ Y.filter (fun z => z ≤ (2 : ℝ) ^ j),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log ((2 : ℝ) ^ j)) * mass (Y.filter (fun y => y ≤ (2 : ℝ) ^ j)))
    {C : Finset ℝ}
    (hCsub : C ⊆ Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j))
    (hCcol : ∀ y ∈ C, inCollar L y)
    {h : ℝ → ℝ} (hh : ∀ y ∈ C, |h y - y| ≤ 20 / L) :
    P_on multR L C h ≤ 160 * P₀ * (2 : ℝ) ^ j * (j : ℝ) := by
  have hjR : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL100 : (100 : ℝ) ≤ L := by linarith
  have hmapsC : ∀ y ∈ C, nearInt y ∈ Finset.Icc 1 (2 ^ j) := by
    intro y hy
    have hy' := Finset.mem_filter.mp (hCsub hy)
    exact nearInt_mem_Icc (by omega) hy'.2.1 hy'.2.2
  have hpair_le : ∀ y ∈ C, ∀ z ∈ C,
      W (h y - h z) * Real.cos (L * (h y - h z)) ≤
        16 / (1 + ((Int.natAbs ((nearInt y : ℤ) - (nearInt z : ℤ)) : ℕ) : ℝ) ^ 2) := by
    intro y hy z hz
    have hdiff : |(h y - h z) - (y - z)| ≤ 1 := by
      have h1 : |(h y - h z) - (y - z)| = |(h y - y) - (h z - z)| := by ring_nf
      rw [h1]
      calc |(h y - y) - (h z - z)| ≤ |h y - y| + |h z - z| := abs_sub _ _
        _ ≤ 20 / L + 20 / L := add_le_add (hh y hy) (hh z hz)
        _ = 40 / L := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hW1 : W (h y - h z) ≤ 2 * W (y - z) := W_le_two_mul hdiff
    have hW2 : W (y - z) ≤ 8 / (1 + ((Int.natAbs ((nearInt y : ℤ) - (nearInt z : ℤ)) : ℕ) : ℝ) ^ 2) := by
      apply W_le_eight_div_one_add_sq
      have habs : ((Int.natAbs ((nearInt y : ℤ) - (nearInt z : ℤ)) : ℕ) : ℝ) =
          |(nearInt y : ℝ) - (nearInt z : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
      rw [habs]
      have hcy := hCcol y hy; have hcz := hCcol z hz
      unfold inCollar at hcy hcz
      have h56 : 56 / L ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have htri : |(nearInt y : ℝ) - (nearInt z : ℝ)| ≤
          |y - (nearInt y : ℝ)| + |z - (nearInt z : ℝ)| + |y - z| := by
        have : (nearInt y : ℝ) - (nearInt z : ℝ) =
            (y - z) - (y - (nearInt y : ℝ)) + (z - (nearInt z : ℝ)) := by ring
        rw [this]
        calc |(y - z) - (y - (nearInt y : ℝ)) + (z - (nearInt z : ℝ))|
            ≤ |(y - z) - (y - (nearInt y : ℝ))| + |z - (nearInt z : ℝ)| := abs_add_le _ _
          _ ≤ |y - z| + |y - (nearInt y : ℝ)| + |z - (nearInt z : ℝ)| := by
              linarith [abs_sub (y - z) (y - (nearInt y : ℝ))]
          _ = |y - (nearInt y : ℝ)| + |z - (nearInt z : ℝ)| + |y - z| := by ring
      have h28 : (28 : ℝ) / L + 28 / L = 56 / L := by ring
      linarith only [htri, hcy, hcz, h56, h28]
    calc W (h y - h z) * Real.cos (L * (h y - h z))
        ≤ W (h y - h z) * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (W_nonneg _)
      _ = W (h y - h z) := mul_one _
      _ ≤ 2 * W (y - z) := hW1
      _ ≤ 2 * (8 / (1 + ((Int.natAbs ((nearInt y : ℤ) - (nearInt z : ℤ)) : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hW2 (by norm_num)
      _ = 16 / (1 + ((Int.natAbs ((nearInt y : ℤ) - (nearInt z : ℤ)) : ℕ) : ℝ) ^ 2) := by ring
  set c : ℕ → ℝ := fun k => mass (C.filter (fun y => nearInt y = k))
  set K : ℕ → ℕ → ℝ := fun k r => 16 / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2)
  have hKsym : ∀ k r, K r k = K k r := by
    intro k r; simp only [K]
    have : Int.natAbs ((r : ℤ) - (k : ℤ)) = Int.natAbs ((k : ℤ) - (r : ℤ)) := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [this]
  have hbound1 : P_on multR L C h ≤
      ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), c k * c r * K k r := by
    calc P_on multR L C h
        ≤ ∑ y ∈ C, ∑ z ∈ C, multR y * multR z * K (nearInt y) (nearInt z) := by
          unfold P_on
          refine Finset.sum_le_sum (fun y hy => Finset.sum_le_sum (fun z hz => ?_))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hpair_le y hy z hz) (mul_nonneg (multR_nonneg y) (multR_nonneg z))
      _ = ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), c k * c r * K k r := by
          rw [← Finset.sum_fiberwise_of_maps_to hmapsC]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hmapsC]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          calc ∑ z ∈ C.filter (fun z => nearInt z = r), ∑ y ∈ C.filter (fun y => nearInt y = k),
                  multR y * multR z * K (nearInt y) (nearInt z)
              = ∑ z ∈ C.filter (fun z => nearInt z = r), ∑ y ∈ C.filter (fun y => nearInt y = k),
                  multR y * multR z * K k r := by
                refine Finset.sum_congr rfl (fun z hz => Finset.sum_congr rfl (fun y hy => ?_))
                rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2]
            _ = c k * c r * K k r := by
                simp only [c, mass]
                simp_rw [← Finset.sum_mul, Finset.mul_sum]
  have hamgm : ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), c k * c r * K k r ≤
      ∑ k ∈ Finset.Icc 1 (2 ^ j), (c k) ^ 2 * ∑ r ∈ Finset.Icc 1 (2 ^ j), K k r := by
    have h1 : ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), c k * c r * K k r ≤
        ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), ((c k) ^ 2 + (c r) ^ 2) / 2 * K k r := by
      refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => ?_))
      apply mul_le_mul_of_nonneg_right _ (by unfold K; positivity)
      nlinarith [sq_nonneg (c k - c r)]
    have h2 : ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), ((c k) ^ 2 + (c r) ^ 2) / 2 * K k r =
        ∑ k ∈ Finset.Icc 1 (2 ^ j), (c k) ^ 2 * ∑ r ∈ Finset.Icc 1 (2 ^ j), K k r := by
      have hsplit : ∀ k r, ((c k) ^ 2 + (c r) ^ 2) / 2 * K k r =
          (c k) ^ 2 * K k r / 2 + (c r) ^ 2 * K k r / 2 := fun k r => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : (∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), (c r) ^ 2 * K k r / 2) =
          ∑ k ∈ Finset.Icc 1 (2 ^ j), ∑ r ∈ Finset.Icc 1 (2 ^ j), (c k) ^ 2 * K k r / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun r _ => by rw [hKsym]))
      rw [hswap, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    linarith
  have hrow : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ j), ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ j), K k r ≤ 80 := by
    intro k hk
    have h := sum_inv_one_add_sq_natAbs hk
    calc ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ j), K k r
        = 16 * ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ j), (1 : ℝ) / (1 + ((Int.natAbs ((k : ℤ) - (r : ℤ)) : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by dsimp only [K]; ring)
      _ ≤ 16 * 5 := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 80 := by norm_num
  have hsq := collar_sq_sum_le hRH hY hj h2j hP₀ hL hAm hCsub hCcol
  calc P_on multR L C h
      ≤ ∑ k ∈ Finset.Icc 1 (2 ^ j), (c k) ^ 2 * ∑ r ∈ Finset.Icc 1 (2 ^ j), K k r := hbound1.trans hamgm
    _ ≤ ∑ k ∈ Finset.Icc 1 (2 ^ j), (c k) ^ 2 * 80 :=
        Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hrow k hk) (sq_nonneg _))
    _ = 80 * ∑ k ∈ Finset.Icc 1 (2 ^ j), (c k) ^ 2 := by rw [← Finset.sum_mul]; ring
    _ ≤ 80 * (2 * P₀ * (2 : ℝ) ^ j * (j : ℝ)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 160 * P₀ * (2 : ℝ) ^ j * (j : ℝ) := by ring

end
end Wg04Proof
