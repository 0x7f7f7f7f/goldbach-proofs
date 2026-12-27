import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
CC0 1.0 Universal. https://creativecommons.org/publicdomain/zero/1.0/
Adapted from rwst/Pisot-Cantor-61 at a464f1cd3c8d14229a2f1d7881773987446d0df0
ForMathlib/Analysis/Equidistribution/ModOne.lean
-/

open scoped Topology

def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

theorem IsEquidistributedModuloOne.tendsto_count_Ico {s : ℕ → ℝ}
    (h : IsEquidistributedModuloOne s) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Filter.atTop.Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => Int.fract (s n) ∈ Set.Ico c d).card : ℝ) / N)
      (𝓝 (d - c)) := by
  have hIcc := h c d hcd (Set.Icc_subset_Icc hc hd)
  have hpt := h d d le_rfl (Set.Icc_subset_Icc (hc.trans hcd) hd)
  simp only [sub_zero, div_one, sub_self] at hIcc hpt

  have key : ∀ (u v N : ℕ), u ≤ v → (u : ℝ) / N ≤ (v : ℝ) / N := by
    intro u v N huv
    have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have huv' : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    calc (u : ℝ) / N = (u : ℝ) * (1 / (N : ℝ)) := by ring
      _ ≤ (v : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right huv' hN
      _ = (v : ℝ) / N := by ring
  have hle : ∀ N : ℕ,
      ((Finset.range N).filter fun n => Int.fract (s n) ∈ Set.Ico c d).card
        ≤ ((Finset.range N).filter fun n => Int.fract (s n) ∈ Set.Icc c d).card := by
    intro N
    refine Finset.card_le_card fun n hn => ?_
    simp only [Finset.mem_filter, Set.mem_Ico, Set.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.1, hn.2.2.le⟩
  have hge : ∀ N : ℕ,
      ((Finset.range N).filter fun n => Int.fract (s n) ∈ Set.Icc c d).card
        ≤ ((Finset.range N).filter fun n => Int.fract (s n) ∈ Set.Ico c d).card
          + ((Finset.range N).filter fun n => Int.fract (s n) ∈ Set.Icc d d).card := by
    intro N
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_Ico, Set.mem_Icc] at hn ⊢
    rcases lt_or_eq_of_le hn.2.2 with hlt | heq
    · exact Or.inl ⟨hn.1, hn.2.1, hlt⟩
    · exact Or.inr ⟨hn.1, heq.ge, heq.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hIcc.sub hpt) hIcc
    (fun N => ?_) (fun N => hle N |> key _ _ N)
  have h1 := key _ _ N (hge N)
  rw [Nat.cast_add, add_div] at h1
  linarith

noncomputable def WeylCriterion (x : ℕ → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 →
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * h * x n)) / N)
      Filter.atTop (𝓝 0)

def IsDenseModuloOne (s : ℕ → ℝ) : Prop :=
  ∀ c d : ℝ, c < d → Set.Icc c d ⊆ Set.Icc (0 : ℝ) 1 → ∃ n, Int.fract (s n) ∈ Set.Icc c d

theorem isDenseModuloOne_iff_subset_closure (s : ℕ → ℝ) :
    IsDenseModuloOne s ↔ Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range (fun n => Int.fract (s n))) := by
  constructor
  · intro hdense x hx
    obtain ⟨hx0, hx1⟩ := hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hsub : Set.Icc (max 0 (x - ε / 2)) (min 1 (x + ε / 2)) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hcd : max 0 (x - ε / 2) < min 1 (x + ε / 2) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    obtain ⟨n, hn⟩ := hdense _ _ hcd hsub
    rw [Set.mem_Icc] at hn
    have hlb : x - ε / 2 ≤ max 0 (x - ε / 2) := le_max_right _ _
    have hub : min 1 (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
    refine ⟨Int.fract (s n), Set.mem_range_self n, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hn.1, hn.2]
  · intro hclosure c d hcd hsub
    have hm : (c + d) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      hsub (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
    obtain ⟨y, ⟨n, hyn⟩, hdist⟩ :=
      (Metric.mem_closure_iff.mp (hclosure hm)) ((d - c) / 2) (by linarith)
    have hfy : Int.fract (s n) = y := hyn
    rw [Real.dist_eq, abs_lt] at hdist
    refine ⟨n, Set.mem_Icc.mpr ?_⟩
    rw [hfy]
    exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩

noncomputable def weylChar (h : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))

theorem continuous_weylChar (h : ℤ) : Continuous (weylChar h) := by
  unfold weylChar; fun_prop

theorem norm_weylChar (h : ℤ) (t : ℝ) : ‖weylChar h t‖ = 1 := by
  unfold weylChar
  simp only [Complex.norm_exp]
  norm_num

theorem weylChar_intCast (h n : ℤ) : weylChar h ((n : ℝ)) = 1 := by
  unfold weylChar
  have hcast : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (((n : ℤ) : ℝ) : ℂ)
      = ((h * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [hcast]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem weylChar_add (h : ℤ) (s t : ℝ) :
    weylChar h (s + t) = weylChar h s * weylChar h t := by
  unfold weylChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem weylCriterion_of_tendsto_sub_int {x y : ℕ → ℝ} {N : ℕ → ℤ}
    (hδ : Filter.Tendsto (fun n => x n - y n - (N n : ℝ)) Filter.atTop (𝓝 0))
    (hy : WeylCriterion y) : WeylCriterion x := by
  intro h hh
  show Filter.Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, weylChar h (x n)) / (M : ℂ))
    Filter.atTop (𝓝 0)
  have hyh : Filter.Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, weylChar h (y n)) / (M : ℂ))
      Filter.atTop (𝓝 0) := hy h hh
  have hfac : ∀ n, weylChar h (x n) = weylChar h (y n) * weylChar h (x n - y n - (N n : ℝ)) := by
    intro n
    have h1 : y n + (x n - y n - (N n : ℝ)) + ((N n : ℤ) : ℝ) = x n := by ring
    calc weylChar h (x n)
        = weylChar h (y n + (x n - y n - (N n : ℝ)) + ((N n : ℤ) : ℝ)) := by rw [h1]
      _ = weylChar h (y n) * weylChar h (x n - y n - (N n : ℝ))
            * weylChar h ((N n : ℤ) : ℝ) := by rw [weylChar_add, weylChar_add]
      _ = weylChar h (y n) * weylChar h (x n - y n - (N n : ℝ)) := by
          rw [weylChar_intCast, mul_one]
  have hnull : Filter.Tendsto (fun n => ‖weylChar h (x n - y n - (N n : ℝ)) - 1‖)
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n => weylChar h (x n - y n - (N n : ℝ))) Filter.atTop
        (𝓝 (weylChar h 0)) := ((continuous_weylChar h).tendsto 0).comp hδ
    have h2 : weylChar h 0 = 1 := by unfold weylChar; simp
    rw [h2] at h1
    simpa using (h1.sub_const 1).norm
  have hces := hnull.cesaro
  have hbound : ∀ M : ℕ,
      ‖(∑ n ∈ Finset.range M, weylChar h (x n)) / (M : ℂ)
          - (∑ n ∈ Finset.range M, weylChar h (y n)) / (M : ℂ)‖
        ≤ (∑ n ∈ Finset.range M, ‖weylChar h (x n - y n - (N n : ℝ)) - 1‖) / (M : ℝ) := by
    intro M
    rw [div_sub_div_same, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_div_iff_of_pos_right hMpos]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
    rw [hfac n, ← mul_one (weylChar h (y n)), mul_assoc, ← mul_sub, norm_mul, norm_weylChar,
      one_mul, one_mul]
  have hdiff : Filter.Tendsto (fun M : ℕ =>
      (∑ n ∈ Finset.range M, weylChar h (x n)) / (M : ℂ)
        - (∑ n ∈ Finset.range M, weylChar h (y n)) / (M : ℂ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    simpa only [div_eq_inv_mul] using hces
  simpa using hdiff.add hyh
