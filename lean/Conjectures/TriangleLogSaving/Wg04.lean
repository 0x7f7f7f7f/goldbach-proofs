import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.Wg04.Constructions

namespace Wg04Proof

open scoped Classical Topology
open Finset MeasureTheory Set Filter

noncomputable section

lemma complete_unique {Γ₁ Γ₂ : Finset ℝ} {T : ℝ} (h₁ : complete Γ₁ T) (h₂ : complete Γ₂ T) :
    Γ₁ = Γ₂ := by
  ext y
  rw [h₁, h₂]

lemma am110a_on_filter {P₀ T₀ T : ℝ} {Y : Finset ℝ} (hY : complete Y T₀)
    (hAm_all : ∀ T : ℝ, 20 ≤ T → ∃ Γ : Finset ℝ,
      (∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ))) ∧
      ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
        (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ D then
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) : ℝ) *
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (z : ℂ)) : ℝ) else 0) ≤
        P₀ * (1 + D * Real.log T) *
          (∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) : ℝ)))
    (hT20 : 20 ≤ T) (hTT₀ : T ≤ T₀) :
    ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Y.filter (fun y => y ≤ T), ∑ z ∈ Y.filter (fun z => z ≤ T),
        if |y - z| ≤ D then multR y * multR z else 0) ≤
      P₀ * (1 + D * Real.log T) * mass (Y.filter (fun y => y ≤ T)) := by
  obtain ⟨Γ, hΓmem, hΓpair⟩ := hAm_all T hT20
  have hmult_eq : ∀ y : ℝ,
      analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) = mult y := by
    intro y; unfold mult; rw [mul_comm Complex.I (y : ℂ)]
  have hΓcomp : complete Γ T := by
    intro y
    rw [hΓmem, Set.mem_Ioc, hmult_eq]
    tauto
  have hEq : Γ = Y.filter (fun y => y ≤ T) := complete_unique hΓcomp (complete_filter_le hY hTT₀)
  intro D hD0 hD2
  have h := hΓpair D hD0 hD2
  rw [hEq] at h
  simp_rw [hmult_eq] at h
  exact h

lemma strictMono_of_ceil_sep {Y : Finset ℝ} {b : ℝ → ℝ} {K : ℕ}
    (hb : ∀ y ∈ Y, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (h1 : y₁ ≤ (K : ℝ)) (h2 : (K : ℝ) < y₂) :
    b y₁ < b y₂ := by
  have hb1 := hb y₁ hy₁; have hb2 := hb y₂ hy₂
  have hc1 : ⌈b y₁⌉₊ ≤ K := by rw [hb1.2]; exact Nat.ceil_le.mpr h1
  have hc2 : K < ⌈b y₂⌉₊ := by rw [hb2.2]; exact Nat.lt_ceil.mpr h2
  have hle1 : b y₁ ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc1)
  have hk2 := (ceil_interval_iff (Nat.ceil_pos.mpr hb2.1)).mp rfl
  have hstep : (K : ℝ) ≤ (⌈b y₂⌉₊ : ℝ) - 1 := by
    have : (K : ℝ) + 1 ≤ (⌈b y₂⌉₊ : ℝ) := by exact_mod_cast hc2
    linarith only [this]
  linarith only [hle1, hk2.1, hstep]

lemma cross_bound_of_dist (hRH : RiemannHypothesis) {Y : Finset ℝ} {T₀ L : ℝ}
    (hY : complete Y T₀) {j : ℕ} (hj : 100 ≤ j) (h2j : (2 : ℝ) ^ j ≤ T₀)
    (hL : 100 ≤ L) {T : ℕ} (hT1 : 1 ≤ T) (hT2 : T ≤ 2 ^ j)
    {A B : Finset ℝ}
    (hA : A ⊆ Y.filter (fun y => y ≤ (T : ℝ)))
    (hB : B ⊆ Y.filter (fun z => (T : ℝ) < z ∧ z ≤ (2 : ℝ) ^ j))
    {b : ℝ → ℝ} (hbA : ∀ y ∈ A, |b y - y| ≤ 20 / L) (hbB : ∀ z ∈ B, |b z - z| ≤ 20 / L) :
    |∑ y ∈ A, ∑ z ∈ B, multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z))| ≤
      128 * (j : ℝ) ^ 3 := by
  have hLpos : 0 < L := by linarith only [hL]
  calc |∑ y ∈ A, ∑ z ∈ B, multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z))|
      ≤ ∑ y ∈ A, |∑ z ∈ B, multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ A, ∑ z ∈ B, |multR y * multR z * W (b y - b z) * Real.cos (L * (b y - b z))| :=
        Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ y ∈ A, ∑ z ∈ B, 2 * (multR y * multR z * W (y - z)) := by
        refine Finset.sum_le_sum (fun y hy => Finset.sum_le_sum (fun z hz => ?_))
        have hdiff : |(b y - b z) - (y - z)| ≤ 1 := by
          have : (b y - b z) - (y - z) = (b y - y) - (b z - z) := by ring
          rw [this]
          calc |(b y - y) - (b z - z)| ≤ |b y - y| + |b z - z| := abs_sub _ _
            _ ≤ 20 / L + 20 / L := add_le_add (hbA y hy) (hbB z hz)
            _ = 40 / L := by ring
            _ ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL])
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (multR_nonneg y), abs_of_nonneg (multR_nonneg z),
          abs_of_nonneg (W_nonneg _)]
        calc multR y * multR z * W (b y - b z) * |Real.cos (L * (b y - b z))|
            ≤ multR y * multR z * W (b y - b z) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                (mul_nonneg (mul_nonneg (multR_nonneg y) (multR_nonneg z)) (W_nonneg _))
          _ = multR y * multR z * W (b y - b z) := mul_one _
          _ ≤ multR y * multR z * (2 * W (y - z)) :=
              mul_le_mul_of_nonneg_left (W_le_two_mul hdiff) (mul_nonneg (multR_nonneg y) (multR_nonneg z))
          _ = 2 * (multR y * multR z * W (y - z)) := by ring
    _ = 2 * ∑ y ∈ A, ∑ z ∈ B, multR y * multR z * W (y - z) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by rw [Finset.mul_sum])
    _ ≤ 2 * (64 * (j : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (cross_W_cut_le hRH hY hj h2j hT1 hT2 hA hB) (by norm_num)
    _ = 128 * (j : ℝ) ^ 3 := by ring

lemma wg04_main (hRH : RiemannHypothesis) :
    ∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      let U := L ^ (2 / 3 : ℝ)
      ∃ Y : Finset ℝ, complete Y (Real.exp U) ∧
      let J := fun j : ℕ => U / 2 ≤ (j : ℝ) * Real.log 2 ∧ (j : ℝ) * Real.log 2 < U
      let band := fun j : ℕ => Y.filter fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j
      let keep := fun b : ℝ → ℝ => StrictMonoOn b (↑Y : Set ℝ) ∧
        (∀ y ∈ Y, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y - y| ≤ 20 / L) ∧
        (∀ j : ℕ, J j → ∀ r ∈ Finset.Icc 1 2,
          (∑ y ∈ band j, multR y * (b y) ^ (r : ℕ)) = ∑ y ∈ band j, multR y * y ^ r)
      ∃ f g : ℝ → ℝ, keep f ∧ keep g ∧ ∀ j : ℕ, J j →
        c * (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤ P_on multR L (Y.filter fun y => y ≤ (2 : ℝ) ^ j) f ∧
        P_on multR L (Y.filter fun y => y ≤ (2 : ℝ) ^ j) g ≤ C * (2 : ℝ) ^ j * (j : ℝ) := by
  obtain ⟨P₀, hP₀, hAm_all⟩ := Conjectures.TriangleLogSaving.Am110a hRH
  set K : ℝ := 100000 * (P₀ + 1)
  have hK : 100000 ≤ K := by dsimp only [K]; linarith only [hP₀]
  have hKpos : 0 < K := by linarith only [hK]
  refine ⟨1 / 10000, 10000 * (P₀ + 1), K ^ (6 : ℕ), by norm_num, by positivity, ?_, ?_⟩
  · have h1 : (100000 : ℝ) ^ (6 : ℕ) ≤ K ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hK 6
    linarith only [h1, show (16 : ℝ) ≤ (100000 : ℝ) ^ (6 : ℕ) by norm_num]
  · intro L hL
    dsimp only
    set U := L ^ (2 / 3 : ℝ)
    have hLpos : 0 < L := by
      have : (0 : ℝ) < K ^ (6 : ℕ) := by positivity
      linarith only [this, hL]
    have hL13 : K ^ (2 : ℕ) ≤ L ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : (K ^ (6 : ℕ)) ^ (1 / 3 : ℝ) = K ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast K 6, ← Real.rpow_mul hKpos.le]
        norm_num
      rwa [h2] at h1
    have hU_ge : K ^ (4 : ℕ) ≤ U := by
      have h1 := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have h2 : (K ^ (6 : ℕ)) ^ (2 / 3 : ℝ) = K ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast K 6, ← Real.rpow_mul hKpos.le]
        norm_num
      rwa [h2] at h1
    have hUL : U * L ^ (1 / 3 : ℝ) = L := by
      dsimp only [U]
      rw [← Real.rpow_add hLpos]
      norm_num
    have hK4_ge : 100000000000000000000 * (P₀ + 1) ≤ K ^ (4 : ℕ) := by
      have hK3 : (100000 : ℝ) ^ (3 : ℕ) ≤ K ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hK 3
      calc 100000000000000000000 * (P₀ + 1)
          = (100000 : ℝ) ^ (3 : ℕ) * (100000 * (P₀ + 1)) := by norm_num; ring
        _ ≤ K ^ (3 : ℕ) * K := mul_le_mul_of_nonneg_right hK3 hKpos.le
        _ = K ^ (4 : ℕ) := by ring
    have hK2_ge : (10000000000 : ℝ) ≤ K ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num) hK 2
      linarith only [this, show (10000000000 : ℝ) = (100000 : ℝ) ^ (2 : ℕ) by norm_num]
    have hU20 : 20 ≤ Real.exp U := by
      have := Real.add_one_le_exp U
      linarith only [this, hU_ge, hK4_ge, hP₀]
    obtain ⟨Y, hYmem, _⟩ := hAm_all (Real.exp U) hU20
    have hY : complete Y (Real.exp U) := by
      intro y
      rw [hYmem, Set.mem_Ioc]
      dsimp only
      have hm : analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) = mult y := by
        unfold mult; rw [mul_comm Complex.I (y : ℂ)]
      rw [hm]; tauto
    refine ⟨Y, hY, ?_⟩
    set J := fun j : ℕ => U / 2 ≤ (j : ℝ) * Real.log 2 ∧ (j : ℝ) * Real.log 2 < U
    set band := fun j : ℕ => Y.filter fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j
    have hJ_props : ∀ j : ℕ, J j →
        1000000 ≤ j ∧ 2000000000000 * P₀ ≤ (j : ℝ) ∧ 1000 * (j : ℝ) ≤ L ∧
        20 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ Real.exp U := by
      intro j hj
      have hl2_lo : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hl2_hi : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hj_lo : U / 2 ≤ (j : ℝ) := by
        have h1 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hl2_hi.le (Nat.cast_nonneg j)
        linarith only [hj.1, h1]
      have hj_hi : (j : ℝ) ≤ 2 * U := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h1 : 0.69 * (j : ℝ) ≤ (j : ℝ) * Real.log 2 := by nlinarith only [hl2_lo, hj0]
        linarith only [hj.2, h1]
      have hj1e6 : 1000000 ≤ j := by
        have : (1000000 : ℝ) ≤ (j : ℝ) := by linarith only [hj_lo, hU_ge, hK4_ge, hP₀]
        exact_mod_cast this
      have hjP : 2000000000000 * P₀ ≤ (j : ℝ) := by linarith only [hj_lo, hU_ge, hK4_ge, hP₀]
      have hjL : 1000 * (j : ℝ) ≤ L := by
        have hU0 : 0 ≤ U := by linarith only [hU_ge, hK4_ge, hP₀]
        have h1 : 2000 * U ≤ U * L ^ (1 / 3 : ℝ) := by nlinarith only [hL13, hK2_ge, hU0]
        linarith only [hj_hi, h1, hUL]
      have h2j_20 : 20 ≤ (2 : ℝ) ^ j := by
        have := two_pow_ge_100 (show 100 ≤ j by omega)
        linarith only [this]
      have h2j_exp : (2 : ℝ) ^ j ≤ Real.exp U := by
        have h1 : Real.log ((2 : ℝ) ^ j) < U := by rw [Real.log_pow]; exact hj.2
        have h2 := Real.exp_le_exp.mpr h1.le
        rwa [Real.exp_log (by positivity)] at h2
      exact ⟨hj1e6, hjP, hjL, h2j_20, h2j_exp⟩
    have hAm_at : ∀ T : ℝ, 20 ≤ T → T ≤ Real.exp U → ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
        (∑ y ∈ Y.filter (fun y => y ≤ T), ∑ z ∈ Y.filter (fun z => z ≤ T),
          if |y - z| ≤ D then multR y * multR z else 0) ≤
        P₀ * (1 + D * Real.log T) * mass (Y.filter (fun y => y ≤ T)) :=
      fun T hT20 hTU => am110a_on_filter hY hAm_all hT20 hTU
    -- Define j_min = ⌈U / (2 log 2)⌉₊
    set j_min : ℕ := ⌈U / (2 * Real.log 2)⌉₊
    have hjmin_iff : ∀ m : ℕ, j_min ≤ m ↔ U / 2 ≤ (m : ℝ) * Real.log 2 := by
      intro m
      rw [Nat.ceil_le, div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)]
      constructor <;> (intro h; linarith only [h])
    have hjmin_ge : 1000000 ≤ j_min := by
      have h1 : (1000000 : ℝ) ≤ U / (2 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)]
        have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
        linarith only [hU_ge, hK4_ge, hP₀, hl2]
      have h2 : (1000000 : ℝ) ≤ (j_min : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hjmin_m1_lt : ((j_min - 1 : ℕ) : ℝ) * Real.log 2 < U / 2 := by
      have hnot : ¬ j_min ≤ j_min - 1 := by omega
      exact lt_of_not_ge (fun h => hnot ((hjmin_iff (j_min - 1)).mpr h))
    have hlow_20 : 20 ≤ (2 : ℝ) ^ (j_min - 1) := by
      have := two_pow_ge_100 (show 100 ≤ j_min - 1 by omega)
      linarith only [this]
    have hlow_exp : (2 : ℝ) ^ (j_min - 1) ≤ Real.exp U := by
      have hU0 : 0 < U := by linarith only [hU_ge, hK4_ge, hP₀]
      have h1 : Real.log ((2 : ℝ) ^ (j_min - 1)) < U := by rw [Real.log_pow]; linarith only [hjmin_m1_lt, hU0]
      have h2 := Real.exp_le_exp.mpr h1.le
      rwa [Real.exp_log (by positivity)] at h2
    have hlow_L : 1000 * ((j_min - 1 : ℕ) : ℝ) ≤ L := by
      have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hU0 : 0 ≤ U := by linarith only [hU_ge, hK4_ge, hP₀]
      have h0 : (0 : ℝ) ≤ ((j_min - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ((j_min - 1 : ℕ) : ℝ) ≤ U := by nlinarith only [hjmin_m1_lt, hl2, h0]
      have h2 : 1000 * U ≤ U * L ^ (1 / 3 : ℝ) := by nlinarith only [hL13, hK2_ge, hU0]
      linarith only [h1, h2, hUL]
    have hL1000 : (1000 : ℝ) ≤ L := by
      have : (100 : ℝ) ≤ ((j_min - 1 : ℕ) : ℝ) := by exact_mod_cast (show 100 ≤ j_min - 1 by omega)
      linarith only [hlow_L, this]
    -- Band uniqueness helper
    have hband_uniq : ∀ {m₁ m₂ : ℕ} {y : ℝ},
        ((2 : ℝ) ^ m₁ / 2 < y ∧ y ≤ (2 : ℝ) ^ m₁) →
        ((2 : ℝ) ^ m₂ / 2 < y ∧ y ≤ (2 : ℝ) ^ m₂) → m₁ = m₂ := by
      intro m₁ m₂ y h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ / 2 := by
          have : m₁ + 1 ≤ m₂ := hlt
          have hp : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) this
          rw [pow_succ] at hp; linarith only [hp]
        linarith only [h1.2, h2.1, hle]
      · have hle : (2 : ℝ) ^ m₂ ≤ (2 : ℝ) ^ m₁ / 2 := by
          have : m₂ + 1 ≤ m₁ := hgt
          have hp : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ := pow_le_pow_right₀ (by norm_num) this
          rw [pow_succ] at hp; linarith only [hp]
        linarith only [h2.2, h1.1, hle]
    -- Choose per-band f_m, g_m and S_low signs u_low
    have hf_ex : ∀ m : ℕ, J m →
        ∃ b : ℝ → ℝ,
          StrictMonoOn b (↑(band m) : Set ℝ) ∧
          (∀ y ∈ band m, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y - y| ≤ 16 / L) ∧
          (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band m, multR y * (b y) ^ r) = ∑ y ∈ band m, multR y * y ^ r) ∧
          0.0002 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 ≤
            P_on multR L (Y.filter (fun y => (5 / 8 : ℝ) * (2 : ℝ) ^ m < y ∧ y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ m)) b := by
      intro m hm
      obtain ⟨hm1, hmP, hmL, hm20, hmexp⟩ := hJ_props m hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact band_lower_map hRH hY hm1 hmexp hP₀ (by linarith only [hmL, hm0]) hmP
        (hAm_at ((2 : ℝ) ^ m) hm20 hmexp)
    have hg_ex : ∀ m : ℕ, J m →
        ∃ b : ℝ → ℝ,
          StrictMonoOn b (↑(band m) : Set ℝ) ∧
          (∀ y ∈ band m, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y - y| ≤ 16 / L) ∧
          (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band m, multR y * (b y) ^ r) = ∑ y ∈ band m, multR y * y ^ r) ∧
          P_on multR L (band m) b ≤ (4000 * P₀ + 20) * (2 : ℝ) ^ m * (m : ℝ) := by
      intro m hm
      obtain ⟨hm1, hmP, hmL, hm20, hmexp⟩ := hJ_props m hm
      exact band_upper_map hRH hY hm1 hmexp hP₀ hmL hmP (hAm_at ((2 : ℝ) ^ m) hm20 hmexp)
    set S_low := Y.filter (fun y => y ≤ (2 : ℝ) ^ (j_min - 1))
    obtain ⟨u_low, hu_low⟩ := exists_good_cell_signs hRH hY (show 100 ≤ j_min - 1 by omega) hlow_exp hP₀
      hlow_L (hAm_at ((2 : ℝ) ^ (j_min - 1)) hlow_20 hlow_exp) (Finset.Subset.refl S_low)
    let fBand : ∀ m : ℕ, J m → ℝ → ℝ := fun m hm => Classical.choose (hf_ex m hm)
    have hfBand_spec : ∀ m (hm : J m),
        StrictMonoOn (fBand m hm) (↑(band m) : Set ℝ) ∧
        (∀ y ∈ band m, 0 < fBand m hm y ∧ ⌈fBand m hm y⌉₊ = ⌈y⌉₊ ∧ |fBand m hm y - y| ≤ 16 / L) ∧
        (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band m, multR y * (fBand m hm y) ^ r) = ∑ y ∈ band m, multR y * y ^ r) ∧
        0.0002 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 ≤
          P_on multR L (Y.filter (fun y => (5 / 8 : ℝ) * (2 : ℝ) ^ m < y ∧ y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ m)) (fBand m hm) :=
      fun m hm => Classical.choose_spec (hf_ex m hm)
    let gBand : ∀ m : ℕ, J m → ℝ → ℝ := fun m hm => Classical.choose (hg_ex m hm)
    have hgBand_spec : ∀ m (hm : J m),
        StrictMonoOn (gBand m hm) (↑(band m) : Set ℝ) ∧
        (∀ y ∈ band m, 0 < gBand m hm y ∧ ⌈gBand m hm y⌉₊ = ⌈y⌉₊ ∧ |gBand m hm y - y| ≤ 16 / L) ∧
        (∀ r ∈ Finset.Icc 1 2, (∑ y ∈ band m, multR y * (gBand m hm y) ^ r) = ∑ y ∈ band m, multR y * y ^ r) ∧
        P_on multR L (band m) (gBand m hm) ≤ (4000 * P₀ + 20) * (2 : ℝ) ^ m * (m : ℝ) :=
      fun m hm => Classical.choose_spec (hg_ex m hm)
    let inAnyBand (y : ℝ) : Prop := ∃ m : ℕ, J m ∧ (2 : ℝ) ^ m / 2 < y ∧ y ≤ (2 : ℝ) ^ m
    let f : ℝ → ℝ := fun y =>
      if h : inAnyBand y then fBand (Classical.choose h) (Classical.choose_spec h).1 y else y
    let g : ℝ → ℝ := fun y =>
      if h : inAnyBand y then gBand (Classical.choose h) (Classical.choose_spec h).1 y
      else if y ≤ (2 : ℝ) ^ (j_min - 1) then cellMap L u_low y else y
    have hf_on_band : ∀ m (hm : J m), ∀ y ∈ band m, f y = fBand m hm y := by
      intro m hm y hy
      have hyb := (Finset.mem_filter.mp hy).2
      have hEx : inAnyBand y := ⟨m, hm, hyb⟩
      dsimp only [f]
      simp only [hEx, dite_true]
      have hspec := Classical.choose_spec hEx
      have hm_eq : Classical.choose hEx = m := hband_uniq hspec.2 hyb
      subst hm_eq
      rfl
    have hg_on_band : ∀ m (hm : J m), ∀ y ∈ band m, g y = gBand m hm y := by
      intro m hm y hy
      have hyb := (Finset.mem_filter.mp hy).2
      have hEx : inAnyBand y := ⟨m, hm, hyb⟩
      dsimp only [g]
      simp only [hEx, dite_true]
      have hspec := Classical.choose_spec hEx
      have hm_eq : Classical.choose hEx = m := hband_uniq hspec.2 hyb
      subst hm_eq
      rfl
    have hnot_band_of_low : ∀ y : ℝ, y ≤ (2 : ℝ) ^ (j_min - 1) → ¬ inAnyBand y := by
      intro y hy ⟨m, hm, hm1, _⟩
      have hjm : j_min ≤ m := (hjmin_iff m).mpr hm.1
      have hpow : (2 : ℝ) ^ (j_min - 1) ≤ (2 : ℝ) ^ m / 2 := by
        have h1 : j_min ≤ m := hjm
        have h2 : (2 : ℝ) ^ j_min ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) h1
        have h3 : (2 : ℝ) ^ j_min = 2 * (2 : ℝ) ^ (j_min - 1) := by
          have : j_min = (j_min - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ]; ring
        linarith only [h2, h3]
      linarith only [hy, hm1, hpow]
    have hg_on_low : ∀ y ∈ S_low, g y = cellMap L u_low y := by
      intro y hy
      have hyl : y ≤ (2 : ℝ) ^ (j_min - 1) := (Finset.mem_filter.mp hy).2
      have hnb := hnot_band_of_low y hyl
      dsimp only [g]; simp only [hnb, hyl, dite_false, ite_true]
    -- Pointwise properties of f and g on Y
    have hf_pt : ∀ y ∈ Y, 0 < f y ∧ ⌈f y⌉₊ = ⌈y⌉₊ ∧ |f y - y| ≤ 20 / L := by
      intro y hy
      have hy0 : 0 < y := ((hY y).mp hy).1
      by_cases hEx : inAnyBand y
      · obtain ⟨m, hm, hyb⟩ := hEx
        have hym : y ∈ band m := Finset.mem_filter.mpr ⟨hy, hyb⟩
        rw [hf_on_band m hm y hym]
        have hp := (hfBand_spec m hm).2.1 y hym
        exact ⟨hp.1, hp.2.1, hp.2.2.trans (div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 20) hLpos.le)⟩
      · dsimp only [f]; simp only [hEx, dite_false]
        exact ⟨hy0, trivial, by rw [sub_self, abs_zero]; positivity⟩
    have hg_pt : ∀ y ∈ Y, 0 < g y ∧ ⌈g y⌉₊ = ⌈y⌉₊ ∧ |g y - y| ≤ 20 / L := by
      intro y hy
      have hy0 : 0 < y := ((hY y).mp hy).1
      by_cases hEx : inAnyBand y
      · obtain ⟨m, hm, hyb⟩ := hEx
        have hym : y ∈ band m := Finset.mem_filter.mpr ⟨hy, hyb⟩
        rw [hg_on_band m hm y hym]
        have hp := (hgBand_spec m hm).2.1 y hym
        exact ⟨hp.1, hp.2.1, hp.2.2.trans (div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 20) hLpos.le)⟩
      · by_cases hyl : y ≤ (2 : ℝ) ^ (j_min - 1)
        · dsimp only [g]; simp only [hEx, hyl, dite_false, ite_true]
          have hp := cellMap_props hL1000 u_low hy0
          exact ⟨hp.1, hp.2.1, hp.2.2.trans (div_le_div_of_nonneg_right (by norm_num : (3.5 : ℝ) ≤ 20) hLpos.le)⟩
        · dsimp only [g]; simp only [hEx, hyl, dite_false, ite_false]
          exact ⟨hy0, trivial, by rw [sub_self, abs_zero]; positivity⟩
    -- Helper: if y1 < y2 in Y are not in the same band and not both low and not both high, an integer 2^k separates them
    have hsep_or_same : ∀ {y₁ y₂ : ℝ}, y₁ ∈ Y → y₂ ∈ Y → y₁ < y₂ →
        (∃ m : ℕ, J m ∧ y₁ ∈ band m ∧ y₂ ∈ band m) ∨
        (y₁ ≤ (2 : ℝ) ^ (j_min - 1) ∧ y₂ ≤ (2 : ℝ) ^ (j_min - 1)) ∨
        (¬ inAnyBand y₁ ∧ ¬ y₁ ≤ (2 : ℝ) ^ (j_min - 1) ∧ ¬ inAnyBand y₂ ∧ ¬ y₂ ≤ (2 : ℝ) ^ (j_min - 1)) ∨
        (∃ K : ℕ, y₁ ≤ (K : ℝ) ∧ (K : ℝ) < y₂) := by
      intro y₁ y₂ hy₁ hy₂ hlt
      by_cases h1l : y₁ ≤ (2 : ℝ) ^ (j_min - 1)
      · by_cases h2l : y₂ ≤ (2 : ℝ) ^ (j_min - 1)
        · exact Or.inr (Or.inl ⟨h1l, h2l⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨2 ^ (j_min - 1), by simpa using h1l, by simpa using lt_of_not_ge h2l⟩))
      · by_cases h1b : inAnyBand y₁
        · obtain ⟨m₁, hm₁, h1a, h1c⟩ := h1b
          by_cases h2c : y₂ ≤ (2 : ℝ) ^ m₁
          · exact Or.inl ⟨m₁, hm₁, Finset.mem_filter.mpr ⟨hy₁, h1a, h1c⟩,
              Finset.mem_filter.mpr ⟨hy₂, h1a.trans hlt, h2c⟩⟩
          · exact Or.inr (Or.inr (Or.inr ⟨2 ^ m₁, by simpa using h1c, by simpa using lt_of_not_ge h2c⟩))
        · by_cases h2b : inAnyBand y₂
          · obtain ⟨m₂, hm₂, h2a, h2c⟩ := h2b
            have h1_le : y₁ ≤ (2 : ℝ) ^ m₂ / 2 := by
              by_contra hgt
              exact h1b ⟨m₂, hm₂, lt_of_not_ge hgt, hlt.le.trans h2c⟩
            have hm2_ge : 1 ≤ m₂ := by have := (hJ_props m₂ hm₂).1; omega
            have hhalf : ((2 ^ (m₂ - 1) : ℕ) : ℝ) = (2 : ℝ) ^ m₂ / 2 := by
              have h2 : (2 : ℝ) ^ m₂ = 2 * (2 : ℝ) ^ (m₂ - 1) := by
                have : m₂ = (m₂ - 1) + 1 := by omega
                conv_lhs => rw [this]
                rw [pow_succ]; ring
              rw [h2]; push_cast; ring
            exact Or.inr (Or.inr (Or.inr ⟨2 ^ (m₂ - 1), by rwa [hhalf], by rwa [hhalf]⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨h1b, h1l, h2b, fun h2l => h1l (hlt.le.trans h2l)⟩))
    have hf_mono : StrictMonoOn f (↑Y : Set ℝ) := by
      intro y₁ hy₁ y₂ hy₂ hlt
      have hy1Y : y₁ ∈ Y := Finset.mem_coe.mp hy₁; have hy2Y : y₂ ∈ Y := Finset.mem_coe.mp hy₂
      rcases hsep_or_same hy1Y hy2Y hlt with ⟨m, hm, h1m, h2m⟩ | ⟨h1l, h2l⟩ | ⟨h1n, _, h2n, _⟩ | ⟨K, hK1, hK2⟩
      · rw [hf_on_band m hm y₁ h1m, hf_on_band m hm y₂ h2m]
        exact (hfBand_spec m hm).1 h1m h2m hlt
      · have h1n := hnot_band_of_low y₁ h1l; have h2n := hnot_band_of_low y₂ h2l
        dsimp only [f]; simp only [h1n, h2n, dite_false]; exact hlt
      · dsimp only [f]; simp only [h1n, h2n, dite_false]; exact hlt
      · exact strictMono_of_ceil_sep (fun y hy => ⟨(hf_pt y hy).1, (hf_pt y hy).2.1⟩) hy1Y hy2Y hK1 hK2
    have hg_mono : StrictMonoOn g (↑Y : Set ℝ) := by
      intro y₁ hy₁ y₂ hy₂ hlt
      have hy1Y : y₁ ∈ Y := Finset.mem_coe.mp hy₁; have hy2Y : y₂ ∈ Y := Finset.mem_coe.mp hy₂
      rcases hsep_or_same hy1Y hy2Y hlt with ⟨m, hm, h1m, h2m⟩ | ⟨h1l, h2l⟩ | ⟨h1n, h1nl, h2n, h2nl⟩ | ⟨K, hK1, hK2⟩
      · rw [hg_on_band m hm y₁ h1m, hg_on_band m hm y₂ h2m]
        exact (hgBand_spec m hm).1 h1m h2m hlt
      · rw [hg_on_low y₁ (Finset.mem_filter.mpr ⟨hy1Y, h1l⟩), hg_on_low y₂ (Finset.mem_filter.mpr ⟨hy2Y, h2l⟩)]
        exact cellMap_strictMonoOn hL1000 u_low ((hY y₁).mp hy1Y).1 ((hY y₂).mp hy2Y).1 hlt
      · dsimp only [g]; simp only [h1n, h1nl, h2n, h2nl, dite_false, ite_false]; exact hlt
      · exact strictMono_of_ceil_sep (fun y hy => ⟨(hg_pt y hy).1, (hg_pt y hy).2.1⟩) hy1Y hy2Y hK1 hK2
    have hf_mom : ∀ j : ℕ, J j → ∀ r ∈ Finset.Icc 1 2,
        (∑ y ∈ band j, multR y * (f y) ^ (r : ℕ)) = ∑ y ∈ band j, multR y * y ^ r := by
      intro j hj r hr
      have hcongr : (∑ y ∈ band j, multR y * (f y) ^ r) = ∑ y ∈ band j, multR y * (fBand j hj y) ^ r :=
        Finset.sum_congr rfl (fun y hy => by rw [hf_on_band j hj y hy])
      rw [hcongr]
      exact (hfBand_spec j hj).2.2.1 r hr
    have hg_mom : ∀ j : ℕ, J j → ∀ r ∈ Finset.Icc 1 2,
        (∑ y ∈ band j, multR y * (g y) ^ (r : ℕ)) = ∑ y ∈ band j, multR y * y ^ r := by
      intro j hj r hr
      have hcongr : (∑ y ∈ band j, multR y * (g y) ^ r) = ∑ y ∈ band j, multR y * (gBand j hj y) ^ r :=
        Finset.sum_congr rfl (fun y hy => by rw [hg_on_band j hj y hy])
      rw [hcongr]
      exact (hgBand_spec j hj).2.2.1 r hr
    refine ⟨f, g, ⟨hf_mono, hf_pt, hf_mom⟩, ⟨hg_mono, hg_pt, hg_mom⟩, ?_⟩
    intro j hj
    obtain ⟨hj1e6, _, _, _, hjexp⟩ := hJ_props j hj
    have hj100 : 100 ≤ j := by omega
    have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1e6
    have h2j_ge : (j : ℝ) ^ 5 ≤ (2 : ℝ) ^ j := pow_five_le_two_pow j (by omega)
    constructor
    · -- Lower bound for f on S_j
      set S := Y.filter (fun y => y ≤ (2 : ℝ) ^ j)
      set Mset := Y.filter (fun y => (5 / 8 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j)
      set Slo := Y.filter (fun y => y ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ j)
      set Shi := Y.filter (fun y => (3 / 4 : ℝ) * (2 : ℝ) ^ j < y ∧ y ≤ (2 : ℝ) ^ j)
      have hXpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hSpart : S = Mset ∪ (Slo ∪ Shi) := by
        ext y; simp only [S, Mset, Slo, Shi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hy, hy2j⟩
          by_cases h1 : y ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ j
          · exact Or.inr (Or.inl ⟨hy, h1⟩)
          · by_cases h2 : y ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j
            · exact Or.inl ⟨hy, lt_of_not_ge h1, h2⟩
            · exact Or.inr (Or.inr ⟨hy, lt_of_not_ge h2, hy2j⟩)
        · rintro (⟨hy, _, h⟩ | ⟨hy, h⟩ | ⟨hy, _, h⟩)
          · exact ⟨hy, by linarith only [h, hXpos]⟩
          · exact ⟨hy, by linarith only [h, hXpos]⟩
          · exact ⟨hy, h⟩
      have hSdisj : Disjoint Mset (Slo ∪ Shi) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        simp only [Mset, Slo, Shi, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h2 with h2 | h2 <;> linarith only [h1.2.1, h1.2.2, h2.2]
      have hLdisj : Disjoint Slo Shi := by
        rw [Finset.disjoint_left]; intro y h1 h2
        simp only [Slo, Shi, Finset.mem_filter] at h1 h2; linarith only [h1.2, h2.2.1, hXpos]
      have hPM : 0.0002 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤ P_on multR L Mset f := by
        have hMband : Mset ⊆ band j := fun y hy => by
          have h := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨h.1, by linarith only [h.2.1, hXpos], by linarith only [h.2.2, hXpos]⟩
        rw [P_on_congr multR L Mset (fun y hy => hf_on_band j hj y (hMband hy))]
        exact (hfBand_spec j hj).2.2.2
      have h58 : ((5 * 2 ^ (j - 3) : ℕ) : ℝ) = (5 / 8 : ℝ) * (2 : ℝ) ^ j := by
        have h2 : (2 : ℝ) ^ j = 8 * (2 : ℝ) ^ (j - 3) := by
          have : j = (j - 3) + 3 := by omega
          conv_lhs => rw [this]
          rw [pow_add]; ring
        rw [h2]; push_cast; ring
      have h34 : ((3 * 2 ^ (j - 2) : ℕ) : ℝ) = (3 / 4 : ℝ) * (2 : ℝ) ^ j := by
        have h2 : (2 : ℝ) ^ j = 4 * (2 : ℝ) ^ (j - 2) := by
          have : j = (j - 2) + 2 := by omega
          conv_lhs => rw [this]
          rw [pow_add]; ring
        rw [h2]; push_cast; ring
      have hCross_lo : |∑ y ∈ Mset, ∑ z ∈ Slo, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z))| ≤
          128 * (j : ℝ) ^ 3 := by
        have hsym : (∑ y ∈ Mset, ∑ z ∈ Slo, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z))) =
            ∑ y ∈ Slo, ∑ z ∈ Mset, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
          rw [show W (f z - f y) = W (f y - f z) by rw [← W_even, neg_sub],
            show Real.cos (L * (f z - f y)) = Real.cos (L * (f y - f z)) by rw [← Real.cos_neg]; congr 1; ring]
          ring
        rw [hsym]
        refine cross_bound_of_dist hRH hY hj100 hjexp (by linarith only [hL1000])
          (show 1 ≤ 5 * 2 ^ (j - 3) by have := Nat.one_le_two_pow (n := j - 3); omega)
          (by have : 2 ^ j = 8 * 2 ^ (j - 3) := by
                have : j = (j - 3) + 3 := by omega
                conv_lhs => rw [this]
                rw [pow_add]; ring
              omega)
          (fun y hy => by simp only [Slo, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by rw [h58]; exact hy.2⟩)
          (fun z hz => by simp only [Mset, Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by rw [h58]; exact hz.2.1, by linarith only [hz.2.2, hXpos]⟩)
          (fun y hy => (hf_pt y (Finset.mem_filter.mp hy).1).2.2)
          (fun z hz => (hf_pt z (Finset.mem_filter.mp hz).1).2.2)
      have hCross_hi : |∑ y ∈ Mset, ∑ z ∈ Shi, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z))| ≤
          128 * (j : ℝ) ^ 3 := by
        refine cross_bound_of_dist hRH hY hj100 hjexp (by linarith only [hL1000])
          (show 1 ≤ 3 * 2 ^ (j - 2) by have := Nat.one_le_two_pow (n := j - 2); omega)
          (by have : 2 ^ j = 4 * 2 ^ (j - 2) := by
                have : j = (j - 2) + 2 := by omega
                conv_lhs => rw [this]
                rw [pow_add]; ring
              omega)
          (fun y hy => by simp only [Mset, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by rw [h34]; exact hy.2.2⟩)
          (fun z hz => by simp only [Shi, Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by rw [h34]; exact hz.2.1, hz.2.2⟩)
          (fun y hy => (hf_pt y (Finset.mem_filter.mp hy).1).2.2)
          (fun z hz => (hf_pt z (Finset.mem_filter.mp hz).1).2.2)
      have hUeq := P_on_union_eq multR L hSdisj f
      rw [← hSpart] at hUeq
      have hCross_split : ∑ y ∈ Mset, ∑ z ∈ Slo ∪ Shi, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z)) =
          (∑ y ∈ Mset, ∑ z ∈ Slo, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z))) +
          (∑ y ∈ Mset, ∑ z ∈ Shi, multR y * multR z * W (f y - f z) * Real.cos (L * (f y - f z))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_union hLdisj)
      have hPnn : 0 ≤ P_on multR L (Slo ∪ Shi) f := P_on_nonneg _ _ _ _
      have h512 : 512 * (j : ℝ) ^ 3 ≤ 0.0001 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by
        have h1 : 512 * (j : ℝ) ≤ 0.0001 * (j : ℝ) ^ 5 := by
          have hj4 : (1000000 : ℝ) ^ 4 ≤ (j : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hjR 4
          have h5 : (j : ℝ) ^ 5 = (j : ℝ) * (j : ℝ) ^ 4 := by ring
          rw [h5]
          have hcoef : (512 : ℝ) ≤ 0.0001 * (j : ℝ) ^ 4 := by linarith only [hj4, show (512 : ℝ) ≤ 0.0001 * (1000000 : ℝ) ^ 4 by norm_num]
          calc 512 * (j : ℝ) ≤ (0.0001 * (j : ℝ) ^ 4) * (j : ℝ) := mul_le_mul_of_nonneg_right hcoef (by linarith only [hjR])
            _ = 0.0001 * ((j : ℝ) * (j : ℝ) ^ 4) := by ring
        have h2 : 512 * (j : ℝ) ≤ 0.0001 * (2 : ℝ) ^ j := by linarith only [h1, h2j_ge]
        calc 512 * (j : ℝ) ^ 3 = (512 * (j : ℝ)) * (j : ℝ) ^ 2 := by ring
          _ ≤ (0.0001 * (2 : ℝ) ^ j) * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = 0.0001 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by ring
      have hlo1 := (abs_le.mp hCross_lo).1; have hhi1 := (abs_le.mp hCross_hi).1
      have hrew : (1 / 10000 : ℝ) * (2 : ℝ) ^ j * (j : ℝ) ^ 2 = 0.0001 * (2 : ℝ) ^ j * (j : ℝ) ^ 2 := by ring
      linarith only [hUeq, hCross_split, hPM, hPnn, hlo1, hhi1, h512, hrew]
    · -- Upper bound for g on S_j via telescoping induction from k = j_min - 1 to j
      have hj_ge_min : j_min - 1 ≤ j := by
        have := (hjmin_iff j).mpr hj.1; omega
      have hind : ∀ k : ℕ, j_min - 1 ≤ k → k ≤ j →
          P_on multR L (Y.filter (fun y => y ≤ (2 : ℝ) ^ k)) g ≤
            (4000 * P₀ + 20) * (2 * (2 : ℝ) ^ k) * (j : ℝ) + 256 * (k : ℝ) * (j : ℝ) ^ 3 := by
        intro k hk1
        induction k, hk1 using Nat.le_induction with
        | base =>
          intro _
          have hcongr : P_on multR L S_low g = P_on multR L S_low (cellMap L u_low) :=
            P_on_congr multR L S_low hg_on_low
          change P_on multR L S_low g ≤ _
          rw [hcongr]
          have hjm_le : ((j_min - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_min
          have hpow0 : 0 ≤ (2 : ℝ) ^ (j_min - 1) := by positivity
          have h1 : (2 * P₀ + 1) * (2 : ℝ) ^ (j_min - 1) * ((j_min - 1 : ℕ) : ℝ) ≤
              (2 * P₀ + 1) * (2 : ℝ) ^ (j_min - 1) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hjm_le (by positivity)
          have h2 : (2 * P₀ + 1) * (2 : ℝ) ^ (j_min - 1) * (j : ℝ) ≤
              (4000 * P₀ + 20) * (2 * (2 : ℝ) ^ (j_min - 1)) * (j : ℝ) := by
            have : 0 ≤ (2 : ℝ) ^ (j_min - 1) * (j : ℝ) := by positivity
            have : 0 ≤ P₀ * ((2 : ℝ) ^ (j_min - 1) * (j : ℝ)) := by positivity
            have hr1 : (2 * P₀ + 1) * (2 : ℝ) ^ (j_min - 1) * (j : ℝ) =
                2 * (P₀ * ((2 : ℝ) ^ (j_min - 1) * (j : ℝ))) + ((2 : ℝ) ^ (j_min - 1) * (j : ℝ)) := by ring
            have hr2 : (4000 * P₀ + 20) * (2 * (2 : ℝ) ^ (j_min - 1)) * (j : ℝ) =
                8000 * (P₀ * ((2 : ℝ) ^ (j_min - 1) * (j : ℝ))) + 40 * ((2 : ℝ) ^ (j_min - 1) * (j : ℝ)) := by ring
            linarith only [hr1, hr2, this, show 0 ≤ (2 : ℝ) ^ (j_min - 1) * (j : ℝ) by positivity]
          have h3 : 0 ≤ 256 * ((j_min - 1 : ℕ) : ℝ) * (j : ℝ) ^ 3 := by positivity
          linarith only [hu_low, h1, h2, h3]
        | succ k hk_ge ih =>
          intro hk1_le
          have hk_le : k ≤ j := by omega
          have hih := ih hk_le
          have hJk1 : J (k + 1) := by
            constructor
            · exact (hjmin_iff (k + 1)).mp (by omega)
            · have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk1_le
              have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log 2 :=
                mul_le_mul_of_nonneg_right this hl2.le
              linarith only [this, hj.2]
          set Sk := Y.filter (fun y => y ≤ (2 : ℝ) ^ k)
          set Sk1 := Y.filter (fun y => y ≤ (2 : ℝ) ^ (k + 1))
          have hsplit : Sk1 = Sk ∪ band (k + 1) := by
            ext y; simp only [Sk1, Sk, band, Finset.mem_union, Finset.mem_filter]
            have hhalf : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by rw [pow_succ]; ring
            rw [hhalf]
            constructor
            · rintro ⟨hy, hle⟩
              by_cases hk : y ≤ (2 : ℝ) ^ k
              · exact Or.inl ⟨hy, hk⟩
              · exact Or.inr ⟨hy, lt_of_not_ge hk, hle⟩
            · rintro (⟨hy, hle⟩ | ⟨hy, _, hle⟩)
              · exact ⟨hy, hle.trans (by rw [pow_succ]; linarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity])⟩
              · exact ⟨hy, hle⟩
          have hdisj : Disjoint Sk (band (k + 1)) := by
            rw [Finset.disjoint_left]; intro y h1 h2
            simp only [Sk, band, Finset.mem_filter] at h1 h2
            have hhalf : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by rw [pow_succ]; ring
            linarith only [h1.2, h2.2.1, hhalf]
          have hUeq := P_on_union_eq multR L hdisj g
          rw [← hsplit] at hUeq
          have hPband : P_on multR L (band (k + 1)) g ≤ (4000 * P₀ + 20) * (2 : ℝ) ^ (k + 1) * (j : ℝ) := by
            rw [P_on_congr multR L (band (k + 1)) (hg_on_band (k + 1) hJk1)]
            have h1 := (hgBand_spec (k + 1) hJk1).2.2.2
            have hle : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk1_le
            exact h1.trans (mul_le_mul_of_nonneg_left hle (by positivity))
          have hCross : |∑ y ∈ Sk, ∑ z ∈ band (k + 1),
              multR y * multR z * W (g y - g z) * Real.cos (L * (g y - g z))| ≤ 128 * (j : ℝ) ^ 3 := by
            have hk1_props := hJ_props (k + 1) hJk1
            have hhalf : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by rw [pow_succ]; ring
            have hC := cross_bound_of_dist hRH hY (show 100 ≤ k + 1 by omega) hk1_props.2.2.2.2
              (by linarith only [hL1000])
              (Nat.one_le_two_pow (n := k))
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
              (A := Sk) (B := band (k + 1))
              (fun y hy => by
                have hy' := Finset.mem_filter.mp hy
                exact Finset.mem_filter.mpr ⟨hy'.1, by simpa using hy'.2⟩)
              (fun z hz => by
                have hz' := Finset.mem_filter.mp hz
                exact Finset.mem_filter.mpr ⟨hz'.1, by simpa [← hhalf] using hz'.2.1, hz'.2.2⟩)
              (fun y hy => (hg_pt y (Finset.mem_filter.mp hy).1).2.2)
              (fun z hz => (hg_pt z (Finset.mem_filter.mp hz).1).2.2)
            have hle : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ (j : ℝ) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk1_le) 3
            exact hC.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
          have hCr2 := (abs_le.mp hCross).2
          have hpow_step : 2 * (2 : ℝ) ^ k + (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
          have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
          rw [hcast_k]
          have hcombine :
              (4000 * P₀ + 20) * (2 * (2 : ℝ) ^ k) * (j : ℝ) + (4000 * P₀ + 20) * (2 : ℝ) ^ (k + 1) * (j : ℝ) =
              (4000 * P₀ + 20) * (2 * (2 : ℝ) ^ (k + 1)) * (j : ℝ) := by
            rw [← add_mul, ← mul_add, hpow_step]
          linarith only [hUeq, hih, hPband, hCr2, hcombine]
      have hfinal := hind j hj_ge_min le_rfl
      have h256 : 256 * (j : ℝ) * (j : ℝ) ^ 3 ≤ (2 : ℝ) ^ j * (j : ℝ) := by
        have h1 : 256 * (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 5 := by
          have hj2 : (1000000 : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hjR 2
          have h5 : (j : ℝ) ^ 5 = (j : ℝ) ^ 3 * (j : ℝ) ^ 2 := by ring
          rw [h5]
          have h256' : (256 : ℝ) ≤ (j : ℝ) ^ 2 := by linarith only [hj2, show (256 : ℝ) ≤ (1000000 : ℝ) ^ 2 by norm_num]
          calc 256 * (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h256' (by positivity)
            _ = (j : ℝ) ^ 3 * (j : ℝ) ^ 2 := by ring
        calc 256 * (j : ℝ) * (j : ℝ) ^ 3 = (256 * (j : ℝ) ^ 3) * (j : ℝ) := by ring
          _ ≤ (j : ℝ) ^ 5 * (j : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (2 : ℝ) ^ j * (j : ℝ) := mul_le_mul_of_nonneg_right h2j_ge (by positivity)
      have hXj : 0 ≤ (2 : ℝ) ^ j * (j : ℝ) := by positivity
      have hPXj : 0 ≤ P₀ * ((2 : ℝ) ^ j * (j : ℝ)) := by positivity
      have hr1 : (4000 * P₀ + 20) * (2 * (2 : ℝ) ^ j) * (j : ℝ) =
          8000 * (P₀ * ((2 : ℝ) ^ j * (j : ℝ))) + 40 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
      have hr2 : 10000 * (P₀ + 1) * (2 : ℝ) ^ j * (j : ℝ) =
          10000 * (P₀ * ((2 : ℝ) ^ j * (j : ℝ))) + 10000 * ((2 : ℝ) ^ j * (j : ℝ)) := by ring
      linarith only [hfinal, h256, hXj, hPXj, hr1, hr2]

end
end Wg04Proof

theorem Conjectures.TriangleLogSaving.Wg04 : (open scoped Classical in
RiemannHypothesis →
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
let complete := fun (Γ : Finset ℝ) (T : ℝ) =>
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < mult y
∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
let U := L^(2/3:ℝ)
∃ Y : Finset ℝ, complete Y (Real.exp U) ∧
let J := fun j : ℕ => U/2 ≤ (j:ℝ)*Real.log 2 ∧ (j:ℝ)*Real.log 2 < U
let band := fun j : ℕ => Y.filter fun y => (2:ℝ)^j/2 < y ∧ y ≤ (2:ℝ)^j
let keep := fun b : ℝ → ℝ => StrictMonoOn b (↑Y : Set ℝ) ∧
 (∀ y ∈ Y, 0 < b y ∧ ⌈b y⌉₊ = ⌈y⌉₊ ∧ |b y-y| ≤ 20/L) ∧
 (∀ j : ℕ, J j → ∀ r ∈ Finset.Icc 1 2,
   (∑ y ∈ band j, (mult y:ℝ)*(b y)^(r:ℕ)) = ∑ y ∈ band j, (mult y:ℝ)*y^r)
let P := fun (b : ℝ → ℝ) (j : ℕ) =>
 let S := Y.filter fun y => y ≤ (2:ℝ)^j
 ∑ y ∈ S, ∑ z ∈ S, (mult y:ℝ)*mult z*(4/(4+(b y-b z)^2))*Real.cos (L*(b y-b z))
∃ f g : ℝ → ℝ, keep f ∧ keep g ∧ ∀ j : ℕ, J j →
 c*(2:ℝ)^j*(j:ℝ)^2 ≤ P f j ∧ P g j ≤ C*(2:ℝ)^j*j) := by
  intro hRH
  exact Wg04Proof.wg04_main hRH
