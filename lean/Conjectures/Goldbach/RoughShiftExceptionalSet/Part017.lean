import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part014
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part016
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model6
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part004

/-! 把二进区间上的例外数合并到整个前缀。使用强归纳，保留向下取整的端点。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 任意正指数的幂次例外界。从闭区间 [X,2X] 合并到整个前缀。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Finset Real
noncomputable section

def PowerThin (θ : ℝ) (P : ℕ → Prop) :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((failures P X).card:ℝ) ≤ C * (X:ℝ)^θ

def blockBad (P : ℕ → Prop) (X : ℕ) := by
  classical
  exact (Icc X (2*X)).filter fun N => Even N ∧ ¬P N

def BlockThin (θ : ℝ) (P : ℕ → Prop) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ((blockBad P X).card:ℝ) ≤ C * (X:ℝ)^θ

theorem BlockThin.transfer {θ : ℝ} {P R : ℕ → Prop} (h : BlockThin θ P)
    (hp : ∀ᶠ N : ℕ in atTop, Even N → P N → R N) : BlockThin θ R := by
  classical
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨M,hm⟩ := eventually_atTop.mp hp
  refine ⟨C,hc,?_⟩
  filter_upwards [hh,eventually_ge_atTop M] with X hX hx
  apply le_trans _ hX
  apply Nat.cast_le.mpr
  apply card_le_card
  intro N hN
  obtain ⟨hn,he,hf⟩ := mem_filter.mp hN
  exact mem_filter.mpr ⟨hn,he,fun ht => hf (hm N (hx.trans (mem_Icc.mp hn).1) he ht)⟩

theorem block_split (P : ℕ → Prop) (X : ℕ) :
    (failures P X).card ≤ (failures P (X/2)).card + (blockBad P (X/2)).card := by
  classical
  apply le_trans _ (card_union_le (failures P (X/2)) (blockBad P (X/2)))
  apply card_le_card
  intro N hN
  obtain ⟨hn,he,hf⟩ := mem_filter.mp hN
  rw [mem_union]
  by_cases ht : N ≤ X/2
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),he,hf⟩)
  have := mem_range.mp hn
  have hv := he
  obtain ⟨k,hk⟩ := hv
  exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega),he,hf⟩)

theorem block_shrink {θ : ℝ} (hθ : 0 < θ) (X : ℕ) :
    ((X/2:ℕ):ℝ)^θ ≤ (1/2:ℝ)^θ * (X:ℝ)^θ := by
  rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]
  apply Real.rpow_le_rpow (by positivity) _ hθ.le
  have hh : 2*((X/2:ℕ):ℝ) ≤ X := by exact_mod_cast (show 2*(X/2) ≤ X by omega)
  linarith only [hh]

theorem BlockThin.global_bound {θ : ℝ} {P : ℕ → Prop} (h : BlockThin θ P)
    (hθ : 0 < θ) : PowerThin θ P := by
  classical
  obtain ⟨K,hk,hb⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp hb
  let r := (1/2:ℝ)^θ
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθ
  have hd := sub_pos.mpr hr
  let C := K/(1-r) + 2*(M:ℝ)+3
  have hc : 0 < C := by dsimp [C]; positivity
  have hck : C*r + K ≤ C := by
    have h₁ : K/(1-r) ≤ C := by dsimp [C]; linarith only [Nat.cast_nonneg (α := ℝ) M]
    have h₂ := (div_le_iff₀ hd).mp h₁
    linarith only [h₂]
  refine ⟨C,hc,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx
    have hv : 1 ≤ (X:ℝ)^θ := Real.one_le_rpow (by exact_mod_cast hx) hθ.le
    by_cases hh : 2*M+2 ≤ X
    · have h₁ := ih (X/2) (by omega) (by omega)
      have h₂ := hM (X/2) (by omega)
      have h₃ := mul_le_mul_of_nonneg_left (block_shrink hθ X) hc.le
      have h₄ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Nat.cast_nonneg (α := ℝ) (X/2)) (Nat.cast_le.mpr (Nat.div_le_self X 2)) hθ.le) hk.le
      have h₅ := mul_le_mul_of_nonneg_right hck (zero_le_one.trans hv)
      have hs : ((failures P X).card:ℝ) ≤ ((failures P (X/2)).card:ℝ) +
          ((blockBad P (X/2)).card:ℝ) := by exact_mod_cast block_split P X
      change C * _ ≤ C * (r * (X:ℝ)^θ) at h₃
      linarith only [h₁,h₂,h₃,h₄,h₅,hs]
    · have h₁ : (failures P X).card ≤ 2*M+2 :=
        (card_le_card (show failures P X ⊆ range (X+1) from filter_subset _ _)).trans
          ((card_range _).trans_le (by omega))
      have h₂ : ((failures P X).card:ℝ) ≤ 2*(M:ℝ)+2 := by exact_mod_cast h₁
      apply le_trans _ (le_mul_of_one_le_right hc.le hv)
      dsimp [C]
      linarith only [h₂,div_pos hk hd]

theorem PowerThin.weaken {θ : ℝ} {P R : ℕ → Prop} (h : PowerThin θ P)
    (hp : ∀ N, P N → R N) : PowerThin θ R := by
  classical
  obtain ⟨C,hc,hk⟩ := h
  refine ⟨C,hc,fun X hx => le_trans ?_ (hk X hx)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro N hN
  obtain ⟨hn,he,hf⟩ := mem_filter.mp hN
  exact mem_filter.mpr ⟨hn,he,fun h => hf (hp N h)⟩

end
end ExceptionalSetResearch.RoughShift

/-! 只使用整段的芒戈尔特卷积。逐偶数去掉高次素数幂，然后套用总量判据。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
noncomputable section

def TotalLower (e : ℝ) (N : ℕ) :=
  singular N*N ≤ weightedPrefix N (N-1) + e*N

def GoldLower (e : ℝ) (N : ℕ) := (1-e)*scale N ≤ gold N

def thirdCost : ℝ := 989317/100000

theorem prime_total_upper {N : ℕ} (hn : 1 ≤ N) :
    primePrefix N (N-1) ≤ gold N * log N ^ 2 := by
  rw [primePrefix,Nat.sub_add_cancel hn,gold,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun k hk => ?_
  rw [primePay]
  split
  · have hl : 0 ≤ log N := log_nonneg (Nat.one_le_cast.mpr hn)
    rw [pow_two]
    exact mul_le_mul (lambda_log hn (mem_range.mp hk).le) (lambda_log hn (Nat.sub_le N k))
      vonMangoldt_nonneg hl
  · exact le_rfl

theorem total_to_prime (ht : 0 < twins) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, TotalLower (e*twins) N → GoldLower e N := by
  obtain ⟨K,hk,hK⟩ := powers_bound
  have hb := eventually_pow_log (a := 1/2) (by norm_num) (show 0 < 2*K by positivity)
    (mul_pos he ht) 1
  filter_upwards [hb,eventually_ge_atTop 2] with N h hn hh
  rw [show (1:ℝ)-1/2=1/2 by ring,← sqrt_eq_rpow,pow_one] at h
  have hv := (abs_le.mp (prefix_powers (by omega : 1 ≤ N) (Nat.sub_le N 1) hK)).2
  have hp := prime_total_upper (by omega : 1 ≤ N)
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have hg := mul_le_mul_of_nonneg_right (singular_ge ht N) (mul_nonneg he.le (Nat.cast_nonneg N))
  rw [GoldLower,scale_eq,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hl)]
  unfold TotalLower at hh
  linarith only [h,hv,hp,hg,hh]

theorem Prepared.of_gold {N : ℕ} (h : Prepared N) (hs : SparseSelection)
    (hz : (N:ℝ)^alpha ≤ 1/1000000*scale N) (hg : GoldLower (1/1000000) N) :
    Built N (bad N) thirdCost := by
  have hh := h.mixed_mass (B := reflected N) (Subset.refl _)
  have hm : ((bad N).card:ℝ) ≤ (26925/10000)*scale N := by
    norm_num [localRate,mixError] at hh
    unfold GoldLower at hg
    linarith only [split_gold N,hg,hh,hz,h.big]
  have h₁ : ((trim N (bad N)).card:ℝ) ≤ (26925/10000)*scale N :=
    (Nat.cast_le.mpr (card_le_card trim_sub)).trans hm
  refine h.build hs (bad_subset N) (h.trimmed (bad_subset N)) (by norm_num [localRate])
    (R := centerRate) ?_ h₁ ?_
  · norm_num [localRate,trimError,centerRate]
  · norm_num [thirdCost,centerRate,spill,windowConst,tailRate]

theorem third_of_total {θ : ℝ} (ht : 0 < twins) (hs : SparseSelection)
    (hp : ∀ᶠ N : ℕ in atTop, Even N → Prepared N)
    (h : BlockThin θ (TotalLower (1/1000000 * twins))) :
    BlockThin θ (fun N => Built N (bad N) thirdCost) := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  apply h.transfer
  filter_upwards [hp,lower_cut_small ht he,total_to_prime ht he] with N hp hz hg he hN
  exact (hp he).of_gold hs hz (hg hN)

end
end ExceptionalSetResearch.RoughShift

/-!
将研究台上的 Goldbach Frontier 模型与粗合数平移题的计数对齐。
模型包含两个端点之间的全部整数，保留主项中的一项端点误差。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section

theorem frontier_twins : C₂ = twins := by
  rw [C₂,twins_nat]
  apply tprod_congr
  intro p
  unfold twinFactor
  by_cases h : p.Prime ∧ 2 < p <;> simp [h]

theorem frontier_series {n : ℕ} (hn : 0 < n) (he : Even n) : series n = singular n := by
  rw [series,ite_eq_left ⟨hn,he⟩,frontier_twins,lk_arithmetic_of.1 n hn he]
  rfl

theorem frontier_weighted {n M : ℕ} (h : n ≤ M) :
    (addCount vM vM M n).re = weightedPrefix n (n-1) := by
  rw [addCount_as_Icc h,Complex.re_sum,weightedPrefix]
  simp only [vM,← Complex.ofReal_mul,Complex.ofReal_re]
  apply sum_subset
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  · intro k hk hkn
    have hu := mem_range.mp hk
    rw [mem_Icc] at hkn
    have h0 : k = 0 := by omega
    simp [h0]

theorem frontier_expand {n M : ℕ} (h : n ≤ M) (v w : ℕ → ℂ) :
    addCount (v+w) (v+w) M n = addCount v v M n + 2*addCount v w M n +
      addCount w w M n := by
  have hs := addCount_comm h w v
  have ha : addCount (v+w) (v+w) M n = addCount v v M n + addCount v w M n +
      addCount w v M n + addCount w w M n := by
    simp only [addCount,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  rw [ha,hs]
  ring

theorem frontier_decompose {X n : ℕ} (h : n ≤ Y X) :
    weightedPrefix n (n-1) = (addCount (f X) (f X) (Y X) n).re +
      2*(addCount (f X) (g X) (Y X) n).re + (addCount (g X) (g X) (Y X) n).re := by
  have hf : f X + g X = vM := by
    funext k
    simp [f]
  have ha := frontier_expand h (f X) (g X)
  rw [hf] at ha
  rw [← frontier_weighted h,ha]
  simp [Complex.mul_re]

theorem frontier_log {K a u : ℝ} (ha : 0 < a) (hu : 0 < u) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, K * x X ^ (1-a) * L X ^ m ≤ u * x X := by
  obtain ⟨M,_,hM⟩ := ps_log_budget_of (K/u) a m ha
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with X h hx
  have hp := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx)
  have hL := zero_le_one.trans (PowerSavingShell.one_le_L hx)
  have ht := (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hL m)).trans (hM X h)
  rw [div_mul_eq_mul_div,div_le_iff₀ hu] at ht
  calc
    _ = (K * L X ^ m) * x X ^ (1-a) := by ring
    _ ≤ (x X ^ a * u) * x X ^ (1-a) :=
      mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le _)
    _ = u * x X := by
      rw [mul_comm (x X ^ a),mul_assoc,← Real.rpow_add hp]
      rw [show a + (1-a) = 1 by ring,Real.rpow_one]

end
end ExceptionalSetResearch.RoughShift
