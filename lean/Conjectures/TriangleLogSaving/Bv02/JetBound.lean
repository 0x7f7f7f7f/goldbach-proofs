import Conjectures.TriangleLogSaving.Bv02.Jet
import Conjectures.TriangleLogSaving.Bv02.Phase

open Finset

namespace BV

private theorem in_box (M n : ℕ) (hM : 1 ≤ M) (hn : n ≤ M) :
    step M ∈ Set.Icc (0 : ℝ) 1 ∧
    freq M n ∈ Set.Icc (0 : ℝ) (2 * Real.pi * (1 + Real.sqrt 2)) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsq : (M : ℝ) ≤ (M : ℝ)^2 := by nlinarith
  have hs := hm.trans hsq
  have hnm : (n : ℝ) ≤ M := by exact_mod_cast hn
  have hn2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hnm 2
  have hp : (0 : ℝ) < (M : ℝ)^2 := lt_of_lt_of_le zero_lt_one hs
  unfold freq a step
  refine ⟨⟨by positivity, div_le_self zero_le_one hs⟩, by positivity, ?_⟩
  rw [mul_one_div, div_le_iff₀ hp, mul_assoc (2 * Real.pi) (1 + Real.sqrt 2), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hnm.trans hsq) (mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg _)))
    (by positivity)

theorem jet_bound (W : ℂ → ℂ) (hw : Differentiable ℂ W) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ M n : ℕ, 1 ≤ M → n ≤ M →
      ∀ k : ℕ, k ≤ d → ∀ z : ℝ, |z| ≤ 1 →
      |jet W k (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) z| ≤ B := by
  let K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi * (1 + Real.sqrt 2)) ×ˢ
    Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  let F := fun k (p : ℝ × ℝ × ℝ × ℝ × ℝ) =>
    |jet W k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2|
  have hf : Continuous (fun p => ∑ k ∈ range (d+1), F k p) :=
    continuous_finsetSum _ fun k _ => (jet_cont W hw k).abs
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro M n hM hn k hk z hz
  let p := (step M, freq M n, Real.cos (a n), Real.sin (a n), z)
  obtain ⟨hs, hb⟩ := in_box M n hM hn
  have hp : p ∈ K := ⟨hs, hb, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩,
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, abs_le.mp hz⟩
  have hsum : F k p ≤ ∑ i ∈ range (d+1), F i p :=
    single_le_sum (f := fun i => F i p) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
  exact hsum.trans ((hC (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _))

end BV
