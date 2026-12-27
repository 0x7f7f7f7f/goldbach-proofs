import Conjectures.Goldbach.RoughShiftUniformCost.Part025
import Conjectures.Goldbach.RoughShiftUniformCost.Part022
import Conjectures.Goldbach.RoughShiftUniformCost.Part030
import Conjectures.Goldbach.RoughShiftUniformCost.Part031
import Conjectures.Goldbach.RoughShiftUniformCost.Part032
import Conjectures.Goldbach.RoughShiftUniformCost.Part026

/-! 把二进区间上的例外数合并到整个前缀。使用强归纳，保留向下取整的端点。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real
noncomputable section

def failures (P : ℕ → Prop) (X : ℕ) := by
  classical
  exact (range (X+1)).filter fun N => Even N ∧ ¬ P N

def Thin (P : ℕ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ((failures P X).card:ℝ) ≤ K * excSize X

theorem excSize_one {X : ℕ} (h : 1 ≤ X) : 1 ≤ excSize X :=
  one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr (by exact_mod_cast h))
    (one_le_pow₀ (ell_one h))

theorem excSize_half {X : ℕ} (h : 2 ≤ X) : excSize (X/2) ≤ 3/4 * excSize X := by
  have h₁ : 1 ≤ X/2 := by omega
  have h₂ : 2 * ((X/2:ℕ):ℝ) ≤ X := by exact_mod_cast (show 2*(X/2) ≤ X by omega)
  have h₃ : ((X/2:ℕ):ℝ) ≤ X := Nat.cast_le.mpr (by omega)
  have h₄ : 0 < ((X/2:ℕ):ℝ) := by exact_mod_cast h₁
  have hl : ell (X/2) ≤ ell X := add_le_add_left (log_le_log h₄ h₃) _
  have hr : sqrt ((X/2:ℕ):ℝ) ≤ 3/4 * sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt h₄.le,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [h₂,h₄]
  rw [excSize,excSize,← mul_assoc]
  exact mul_le_mul hr (pow_le_pow_left₀ (zero_le_one.trans (ell_one h₁)) hl _)
    (pow_nonneg (zero_le_one.trans (ell_one h₁)) _) (by positivity)

theorem failures_add {X : ℕ} {ε : ℝ} {P : ℕ → Prop}
    (h : ∀ N, Shell X N → Even N → Regular X N ε → P N) :
    (failures P X).card ≤ (failures P (X/2)).card + (offGrid X ε).card := by
  classical
  apply le_trans _ (card_union_le (failures P (X/2)) (offGrid X ε))
  apply card_le_card
  intro N hn
  obtain ⟨hx,he,hp⟩ := mem_filter.mp hn
  rw [mem_union]
  by_cases hm : N ≤ X/2
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),he,hp⟩)
  exact Or.inr (mem_filter.mpr ⟨hx,fun hg =>
    hp (h N ⟨by omega,Nat.lt_succ_iff.mp (mem_range.mp hx)⟩ he hg)⟩)

theorem thin_of_regular {ε : ℝ} {P : ℕ → Prop} (hm : MomentInput) (he : 0 < ε)
    (h : ∀ᶠ X : ℕ in atTop, ∀ N, Shell X N → Even N → Regular X N ε → P N) : Thin P := by
  classical
  obtain ⟨K,hk,hk'⟩ := grid_bound hm he
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h.and hk').and (eventually_ge_atTop 2))
  let C : ℝ := 4*K+(M:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx
    have hs := excSize_one hx
    by_cases hmx : M ≤ X
    · obtain ⟨⟨hr,hb⟩,hx'⟩ := hM X hmx
      have h₁ := ih (X/2) (by omega) (by omega)
      have h₂ : ((failures P X).card:ℝ) ≤
          ((failures P (X/2)).card:ℝ) + ((offGrid X ε).card:ℝ) := by
        exact_mod_cast failures_add hr
      have h₃ := mul_le_mul_of_nonneg_left (excSize_half hx') hc.le
      have h₄ : 4*K ≤ C := by unfold C; linarith only [Nat.cast_nonneg (α := ℝ) M]
      linarith only [h₁,h₂,h₃,hb,mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans hs)]
    · have h₁ : (failures P X).card ≤ M :=
        (card_le_card (show failures P X ⊆ range (X+1) from filter_subset _ _)).trans
          ((card_range _).trans_le (by omega))
      apply (Nat.cast_le.mpr h₁).trans
      apply le_trans _ (le_mul_of_one_le_right hc.le hs)
      unfold C
      linarith only [hk]

theorem thin_mono {P Q : ℕ → Prop} (h : Thin P) (himp : ∀ N, P N → Q N) : Thin Q := by
  classical
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,fun X hx => le_trans ?_ (h X hx)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro N hn
  obtain ⟨hx,he,hq⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hx,he,fun hp => hq (himp N hp)⟩

end
end UniformCostResearch.RoughShift

/-! 本题费用常数 10 的例外计数。保留每个偶数自己的筛限和奇异级数。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real
noncomputable section

theorem all_prefix_moments : MomentInput :=
  moment_input summable_input (uniform_input ratio_input summable_input arc_input) bessel_input

theorem regular_solution : ∀ᶠ X : ℕ in atTop,
    ∀ N, Shell X N → Even N → Regular X N tolerance → DensePairs N ∧ Sharp N := by
  obtain ⟨c,hc,hp⟩ := progression_input
  have hm : Multipliable twinAt := Dyadic2k.P3star.twinFactor_multipliable
  have hg := control_eventually twins_pos hm series_input ratio_input hc hp
  filter_upwards [hg,shell_lift lowCut_small,shell_lift (eventually_ge_atTop meshSize),
    shell_lift local_bound,shell_lift (ample twins_pos)] with X h hl hn hu hk
  intro N hN he hr
  have hd := dense_of_grid twins_pos (hn N hN) hN (hl N hN) (h N hN he hr)
  exact ⟨hd,sharp_of_dense priced_sparse (hu N hN) hd (hk N hN)⟩

theorem thin_sharp : Thin (fun N => DensePairs N ∧ Sharp N) :=
  thin_of_regular all_prefix_moments (tolerance_pos twins_pos) regular_solution

/-- 除了同一批例外，取得最小配额的正差互异平移，费用常数至多 9.00118。 -/
theorem almost_all_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((failures Sharp X).card:ℝ) ≤ C * (sqrt X * (log X + 2)^3) :=
  thin_mono thin_sharp (fun _ h => h.2)

/-- 对原题逐个偶数的谓词直接计数，包括所有小偶数在内。 -/
theorem almost_all_search :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((failures (fun N => Search N (scale N) (bad N)) X).card:ℝ) ≤
        C * (sqrt X * (log X + 2)^3) :=
  thin_mono thin_sharp (fun _ h => sharp_search h.2)

end
end UniformCostResearch.RoughShift

/-! 把高模数估计和反射集的整数重叠组合起来。所有系数均针对题面的归一化。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter Real
noncomputable section

theorem prepared : ∀ᶠ N : ℕ in atTop, Even N → Prepared N := by
  filter_upwards [high_intervals,local_bound,ample twins_pos,
    scale_large twins_pos 10000000000000000 (by norm_num)] with N h hl hk hb he
  exact ⟨⟨hl,hb,h he⟩,hk⟩

/-- 所有充分大的偶数，适用于粗数反射集的任意子集。 -/
theorem high_search : ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    ∀ B ⊆ reflected N, Built N B (1356739/100000) := by
  obtain ⟨M,h⟩ := eventually_atTop.mp prepared
  refine ⟨max M 4,le_max_right _ _,?_⟩
  intro N hn he B hb
  exact (h N ((le_max_left _ _).trans hn) he).universal priced_sparse hb

theorem high_sufficient (h : ∀ᶠ N : ℕ in atTop, Even N →
    ((bad N).card:ℝ) ≤ 272157/100000 * scale N) : Target := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (prepared.and h)
  refine ⟨max M 4,le_max_right _ _,?_⟩
  intro N hn he
  obtain ⟨hp,hm⟩ := hM N ((le_max_left _ _).trans hn)
  exact ((hp he).small priced_sparse (bad_subset N) (hm he)).search le_rfl

theorem high_regular : ∀ᶠ X : ℕ in atTop,
    ∀ N, Shell X N → Even N → Regular X N tolerance →
      DensePairs N ∧ Built N (bad N) strongCost := by
  filter_upwards [regular_solution,shell_lift prepared] with X h hh N hn he hr
  have hd := (h N hn he hr).1
  exact ⟨hd,(hh N hn he).dense priced_sparse hd⟩

theorem high_thin : Thin (fun N => DensePairs N ∧ Built N (bad N) strongCost) :=
  thin_of_regular all_prefix_moments (tolerance_pos twins_pos) high_regular

/-- 在原题所需的最小基数下，费用界 7.214 的例外计数。 -/
theorem high_almost_all :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((failures (fun N => Built N (bad N) (7214/1000)) X).card:ℝ) ≤
        C * (sqrt X * (log X + 2)^3) :=
  thin_mono high_thin (fun _ h => h.2)

end
end UniformCostResearch.RoughShift
