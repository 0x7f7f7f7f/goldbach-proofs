import Conjectures.Goldbach.RoughShiftExceptionalSet.Part013
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part009
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part016
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part031
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part035
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part036
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part017
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part024

/-! 在有区间素数对下界的偶数上，直接从反射总量中扣掉素数项。
两端平移的费用保留原来的有序计数。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def pairConst : ℝ := 300765/100000
def savedCost : ℝ := 900118/100000

def Sharp (N : ℕ) : Prop := ∃ A ⊆ bands N, A.card = quota N (scale N) ∧ UniqueDiff A ∧
  Fits N (scale N) (bad N) A ∧
  (N:ℝ) * cost (bad N) A ≤ savedCost * ((A.card:ℝ)*scale N)^2

theorem sharp_search {N : ℕ} (h : Sharp N) : Search N (scale N) (bad N) := by
  obtain ⟨A,_,_,_,ha,_⟩ := h
  exact ⟨A,ha⟩

theorem density_subtract {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) (a b : ℕ) :
    (N:ℝ) * (slice (bad N) a b).card ≤
      ((rawConst-1) * ((b-a:ℕ):ℝ) + (allowance+edgeLoss) * N) * scale N := by
  have he : slice (bad N) a b = slice (bad N) a (min b N) := by
    ext k
    simp only [slice,mem_filter,lt_min_iff]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2,bad_lt h.1⟩,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩
  have hy : 0 ≤ scale N := by linarith only [hl.scale_large]
  have hu := hl.intervals (reflected N) (Subset.refl _) a (min b N)
  rw [← split_slice,Nat.cast_add] at hu
  have h₁ := hd a (min b N) (min_le_right _ _)
  have h₂ : ((min b N-a:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  rw [he]
  linarith only [hu,h₁,mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (by norm_num [rawConst] : 0 ≤ rawConst-1) hy)]

theorem density_window {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) {a b W : ℕ}
    (h₁ : b-a ≤ W) (h₂ : N ≤ 20000*W) :
    (N:ℝ) * (slice (bad N) a b).card ≤ pairConst * (W:ℝ) * scale N := by
  apply (density_subtract hl hd a b).trans
  apply mul_le_mul_of_nonneg_right _ (by linarith only [hl.scale_large] : 0 ≤ scale N)
  have hb : ((b-a:ℕ):ℝ) ≤ W := by exact_mod_cast h₁
  have hw : (N:ℝ) ≤ 20000*W := by exact_mod_cast h₂
  norm_num [rawConst,pairConst,edgeLoss,allowance,meshSize]
  linarith only [hb,hw,Nat.cast_nonneg (α := ℝ) W]

theorem dense_mass {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) :
    ((bad N).card:ℝ) ≤ pairConst * scale N := by
  have he : slice (bad N) 0 N = bad N := filter_eq_self.mpr (fun _ hm =>
    ⟨Nat.zero_le _,bad_lt hm⟩)
  have h := density_window hl hd (a := 0) (b := N) (W := N) (by omega) (by omega)
  rw [he] at h
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := hl.large; omega)
  apply le_of_mul_le_mul_left _ hn
  linarith only [h]

theorem dense_cost {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) :
    (N:ℝ)*cost (bad N) (bands N) ≤ ((bands N).card:ℝ)^2 * (savedCost * scale N ^ 2) := by
  have hy : 0 ≤ scale N := by linarith only [hl.scale_large]
  have hc : 0 ≤ pairConst := by norm_num [pairConst]
  have hw : ∀ j, (N:ℝ) * (window (bad N) (width N) j).card ≤
      pairConst * (width N:ℝ) * scale N := fun j =>
    density_window hl hd (a := j+1-width N) (b := j+1) (by omega) (by unfold width; omega)
  apply (bands_cost hl.large hy hc (fun _ h => bad_lt h) hw).trans
  have h₁ := mul_le_mul_of_nonneg_left (dense_mass hl hd)
    (show 0 ≤ 201/202*pairConst*((bands N).card:ℝ)^2*scale N by positivity)
  have h₂ : 201/202*pairConst*pairConst ≤ savedCost := by norm_num [pairConst,savedCost]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂
    (sq_nonneg (((bands N).card:ℝ)*scale N))]

theorem sharp_of_dense {N : ℕ} (hs : SparseSelection) (hl : LocalBound N) (hd : DensePairs N)
    (hk : 4 * (quota N (scale N))^4 ≤ (bands N).card) : Sharp N := by
  have hn : 0 < N := by have := hl.large; omega
  have hy : 0 < scale N := by linarith only [hl.scale_large]
  obtain ⟨A,ha,he,hq,hp,hw,hc⟩ := sparse_bound hs hn hy (bands_subset hl.large) hk
    (dense_cost hl hd)
  have h : (N:ℝ) * cost (bad N) A ≤ savedCost * ((A.card:ℝ)*scale N)^2 := by
    linarith only [hc]
  exact ⟨A,ha,he,hq,⟨hp,hw,h.trans (mul_le_mul_of_nonneg_right
    (by norm_num [savedCost] : savedCost ≤ 10) (sq_nonneg _))⟩,h⟩

end
end ExceptionalSetResearch.RoughShift

/-! 本题费用常数 10 的例外计数。保留每个偶数自己的筛限和奇异级数。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 把高模数估计和反射集的整数重叠组合起来。所有系数均针对题面的归一化。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 截断误差在一个固定网格上足够小时，恢复所有移动区间的真素数对下界。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section

def cutTolerance := tolerance / 4

def RegularCuts (X n : ℕ) : Prop :=
  ∀ U ∈ nodes (2*X), |cutError X U n| ≤ cutTolerance*x X

theorem cut_tolerance_pos : 0 < cutTolerance := div_pos (tolerance_pos twins_pos) (by norm_num)

theorem cut_main_bound {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ Y X → Even n → ∀ U : ℕ, U ≤ n →
      |cutError X U n| ≤ u*x X →
      |weightedPrefix n U - (U:ℝ)*singular n| ≤ 5*u*x X := by
  filter_upwards [frontier_cut_error hu,frontier_series_error hu,lk_arithmetic_of.2.2 u hu,
    eventually_ge_atTop 1] with X h₁ h₂ h₃ hx
  intro n hX hn he U huN hu'
  have hp := hx.trans hX
  let V := min U (n-1)
  have hv : V ≤ n := (min_le_left _ _).trans huN
  have hv' : (V:ℝ) ≤ 2*x X := by
    rw [← PowerSavingGap.cast_Y]
    exact Nat.cast_le.mpr (hv.trans hn)
  have hd : |(V:ℝ)-(U:ℝ)| ≤ 1 := by
    have ht : (U:ℝ) ≤ (V:ℝ)+1 := by
      exact_mod_cast (show U ≤ V+1 by unfold V; omega)
    have hvu : (V:ℝ) ≤ U := Nat.cast_le.mpr (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith only [ht],by linarith only [hvu]⟩
  have hs := h₂ n hp hn
  have ha := h₃ n hp hn he
  rw [frontier_series hp he] at hs ha
  have hb : |(V:ℝ)*(singularTrunc (Q₀ X) n - singular n)| ≤ 2*x X*u := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hv' ha (abs_nonneg _) (le_trans (Nat.cast_nonneg _) hv')
  have hc : |((V:ℝ)-U)*singular n| ≤ 1*(u*x X) := by
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) zero_le_one
  rw [cut_prime_split hn U huN]
  obtain ⟨a,b⟩ := abs_le.mp (h₁ n hn U)
  obtain ⟨c,d⟩ := abs_le.mp hu'
  obtain ⟨e₁,e₂⟩ := abs_le.mp hb
  obtain ⟨j,k⟩ := abs_le.mp hc
  dsimp only [V] at e₁ e₂ j k
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d,e₁,e₂,j,k]

theorem cut_prime_bounds :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ Y X → Even n → RegularCuts X n →
      ∀ U ∈ nodes (2*X), U ≤ n →
        |primePrefix n U - (U:ℝ)*singular n| ≤ 2*tolerance*x X := by
  obtain ⟨K,hk,hK⟩ := powers_bound
  have h := eventually_pow_log (a := 1/2) (by norm_num) (show 0 < 2*K by positivity)
    cut_tolerance_pos 1
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [cut_main_bound cut_tolerance_pos,eventually_ge_atTop M,eventually_ge_atTop 1]
    with X hh hx hx₁
  intro n hX hn he hr U hu huN
  have hv := hM n (hx.trans hX)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow,pow_one] at hv
  have h₁ := (prefix_powers (hx₁.trans hX) huN hK).trans hv
  have h₂ := hh n hX hn he U huN (hr U hu)
  have h₃ : cutTolerance*n ≤ cutTolerance*(2*x X) := by
    rw [← PowerSavingGap.cast_Y]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) cut_tolerance_pos.le
  have h₄ := mul_nonneg cut_tolerance_pos.le (show 0 ≤ x X from Nat.cast_nonneg _)
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,d⟩ := abs_le.mp h₂
  unfold cutTolerance at a b c d h₃ h₄
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d,h₃,h₄]

theorem cut_control :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ Y X → Even n → RegularCuts X n →
      GridControl (2*X) n := by
  filter_upwards [cut_prime_bounds] with X h
  intro n hX hn he hr U hu V hv hvu huN
  have h₁ := (abs_le.mp (h n hX hn he hr U hu huN)).1
  have h₂ := (abs_le.mp (h n hX hn he hr V hv (hvu.trans huN))).2
  rw [Nat.cast_sub hvu,Nat.cast_mul,Nat.cast_ofNat]
  unfold x at h₁ h₂
  linarith only [h₁,h₂,mul_nonneg (tolerance_pos twins_pos).le (Nat.cast_nonneg (α := ℝ) X)]

theorem controlled_dense :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X < n → n ≤ 2*X → Even n → RegularCuts X n →
      DensePairs n ∧ Built n (bad n) strongCost := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lowCut_small.and prepared)
  filter_upwards [cut_control,eventually_ge_atTop M,eventually_ge_atTop meshSize] with X h hx hm
  intro n hX hn he hr
  have hs : Shell (2*X) n := ⟨by omega,hn⟩
  obtain ⟨hc,hp⟩ := hM n (hx.trans hX.le)
  have hd := dense_of_grid twins_pos (hm.trans hX.le) hs hc (h n hX.le hn he hr)
  exact ⟨hd,(hp he).dense priced_sparse hd⟩

end
end ExceptionalSetResearch.RoughShift
