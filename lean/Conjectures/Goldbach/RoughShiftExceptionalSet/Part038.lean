import Conjectures.Goldbach.RoughShiftExceptionalSet.Spectrum3
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part019
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part037
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part024
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part025

/-!
用一般系数定理控制所有素数对数量不足的偶数。
阈值是一个正的相对比例，特别包含有少量表示的情形。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section

theorem third_total {θ u : ℝ} (hθ : 1/3 < θ) (hu : 0 < u) :
    BlockThin θ (TotalLower u) := by
  classical
  obtain ⟨δ,hδ,C,hc,hf⟩ := general_coefficient_third LFunction_eq_zero_re θ hθ
  have he : 0 < u/4 := by positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop 3,frontier_model he,frontier_mixed he,
    eventually_pow_log hδ zero_lt_one he 0] with X hx ha hb hg
  rw [one_mul,pow_zero,mul_one] at hg
  apply le_trans _ (hf X hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,heven,hl⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have hp : 1 ≤ n := by omega
  have hc := (abs_le.mp (ha n hp h₂ heven)).1
  have hm := (abs_le.mp (hb n hp h₂)).1
  have hs := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) hu.le
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra! h
  have hn' := (abs_lt.mp h).1
  apply hl
  rw [TotalLower,frontier_decompose (X := X) h₂]
  unfold x at hc hm
  linarith only [hc,hm,hn',hs,hg]

theorem third_gold {θ u : ℝ} (hθ : 1/3 < θ) (hu : 0 < u) :
    PowerThin θ (GoldLower u) :=
  ((third_total hθ (mul_pos hu twins_pos)).transfer
    ((total_to_prime twins_pos hu).mono fun _ h _ => h)).global_bound (by linarith)

theorem third_built {θ : ℝ} (hθ : 1/3 < θ) :
    PowerThin θ (fun N => Built N (bad N) thirdCost) :=
  (third_of_total twins_pos priced_sparse prepared
    (third_total hθ (mul_pos (by norm_num) twins_pos))).global_bound (by linarith)

theorem third_search {θ : ℝ} (hθ : 1/3 < θ) :
    PowerThin θ (fun N => Search N (scale N) (bad N)) :=
  (third_built hθ).weaken fun _ h => h.search (by norm_num [thirdCost])

end
end ExceptionalSetResearch.RoughShift

/-! 合并网格的例外集。保留每一个区间的真素数对下界与最小配额的平移结论。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section

def irregularCuts (X : ℕ) := (Icc X (2*X)).filter fun n => ¬RegularCuts X n

theorem member_block_bad {P : ℕ → Prop} {X n : ℕ} :
    n ∈ blockBad P X ↔ n ∈ Icc X (2*X) ∧ Even n ∧ ¬ P n := by
  simp only [blockBad,mem_filter]

theorem member_cut_error {X n : ℕ} :
    n ∈ irregularCuts X ↔ n ∈ Icc X (2*X) ∧ ¬ RegularCuts X n := by
  simp only [irregularCuts,mem_filter]

theorem count_checks (S T A : Finset ℕ) (v : ℕ → ℕ → ℝ) {u C : ℝ}
    (h : ∀ U, ((S.filter fun n => u < |v U n|).card:ℝ) ≤ C)
    (hA : ∀ n ∈ A, n ∈ S ∧ ¬∀ U ∈ T, |v U n| ≤ u) :
    (A.card : ℝ) ≤ (T.card:ℝ)*C := by
  let E := fun U => S.filter fun n => u < |v U n|
  have hs : A ⊆ T.biUnion E := by
    intro n hn
    by_contra hf
    apply (hA n hn).2
    intro U hu
    exact le_of_not_gt fun he => hf (mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨(hA n hn).1,he⟩⟩)
  calc
    _ ≤ ((∑ U ∈ T, (E U).card : ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ _U ∈ T, C := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun U _ => h U
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem irregular_count {θ : ℝ} (hθ : 1/3 < θ) :
    ∀ᶠ X : ℕ in atTop, ((irregularCuts X).card:ℝ) ≤
      ((meshSize:ℝ)+1)*2*(X:ℝ)^θ := by
  filter_upwards [cut_count hθ cut_tolerance_pos] with X hc
  have hn : ((nodes (2*X)).card:ℝ) ≤ (meshSize:ℝ)+1 := by exact_mod_cast nodes_card (2*X)
  rw [mul_assoc]
  exact (count_checks (Icc X (2*X)) (nodes (2*X)) (irregularCuts X) (cutError X)
    (u := cutTolerance*x X) (C := 2*x X ^ θ) hc (fun _ h => member_cut_error.mp h)).trans
    (mul_le_mul_of_nonneg_right hn (by unfold x; positivity))

theorem third_regular {θ : ℝ} (hθ : 1/3 < θ) :
    BlockThin θ (fun n => DensePairs n ∧ Built n (bad n) strongCost) := by
  refine ⟨1+((meshSize:ℝ)+1)*2,by positivity,?_⟩
  filter_upwards [irregular_count hθ,controlled_dense,eventually_ge_atTop 1] with X hc hd hx
  have hs : blockBad (fun n => DensePairs n ∧ Built n (bad n) strongCost) X ⊆
      insert X (irregularCuts X) := by
    intro n hn
    obtain ⟨hi,he,hf⟩ := member_block_bad.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    rcases h₁.eq_or_lt with h|h
    · exact mem_insert.mpr (Or.inl h.symm)
    exact mem_insert.mpr (.inr (member_cut_error.mpr ⟨hi,fun hr => hf (hd n h h₂ he hr)⟩))
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_insert_le _ _)))
  rw [Nat.cast_add,Nat.cast_one]
  have h₀ := Real.one_le_rpow (Nat.one_le_cast.mpr hx) (show 0 ≤ θ by linarith)
  linarith only [h₀,hc]

/-- 在不超过任意给定上界的偶数中，任意大于三分之一的指数都可控制全部例外。 -/
theorem third_dense {θ : ℝ} (hθ : 1/3 < θ) :
    PowerThin θ (fun n => DensePairs n ∧ Built n (bad n) strongCost) :=
  (third_regular hθ).global_bound (by linarith)

theorem third_strong {θ : ℝ} (hθ : 1/3 < θ) :
    PowerThin θ (fun n => Built n (bad n) (7214/1000)) :=
  (third_dense hθ).weaken fun _ h => by
    simpa only [strongCost] using h.2

end
end ExceptionalSetResearch.RoughShift

/-! 全区间上界和真素数对下界分别合并。两组网格的例外指数相同。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section

theorem Prepared.build_full {N : ℕ} {B : Finset ℕ} {r R M C : ℝ}
    (h : Prepared N) (hs : SparseSelection) (hb : B ⊆ reflected N)
    (hu : UpperOn N B r trimError) (hr : 0 ≤ r)
    (hR : r+20000*trimError ≤ R) (hm : (B.card:ℝ) ≤ M*scale N)
    (hc : 201/202*R*M ≤ C) : Built N B C := by
  have hy : 0 < scale N := by linarith only [h.big]
  have hn : 0 < N := by have := h.large; omega
  have hp : 0 ≤ R := by
    have : 0 ≤ trimError := by norm_num [trimError]
    linarith only [this,hR,hr]
  have hd : ∀ m ∈ B, m < N :=
    fun _ hm => (rough_range (mem_filter.mp (hb hm)).1).2
  have hw : ∀ j, (N:ℝ) * (window B (width N) j).card ≤ R*(width N:ℝ)*scale N :=
    fun j => hu.band hy.le hr hR (a := j+1-width N) (b := j+1) (by omega) (by unfold width; omega)
  have h₁ := bands_cost h.large hy.le hp hd hw
  have h₂ := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 201/202*R*((bands N).card:ℝ)^2*scale N by positivity)
  have hh : (N:ℝ)*cost B (bands N) ≤ ((bands N).card:ℝ)^2 * (C*(scale N)^2) := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hc
      (sq_nonneg (((bands N).card:ℝ)*scale N))]
  obtain ⟨A,ha,he,hq,hp,hw,hc⟩ := sparse_bound hs hn hy (bands_subset h.large) h.enough hh
  exact ⟨A,ha,he,hq,hp,hw,by linarith only [hc]⟩

theorem Prepared.broad {n : ℕ} (h : Prepared n) (hd : DensePairs n)
    (hu : UpperOn n (reflected n) broadLocal broadError) :
    Built n (bad n) (6352452/1000000) := by
  have hy : 0 ≤ scale n := by linarith only [h.big]
  have ht := broad_bad hy hu hd
  have hr : 0 ≤ broadLocal-1 := by norm_num [broadLocal]
  have hR : broadLocal-1+20000*trimError ≤ 2526669/1000000 := by
    norm_num [broadLocal,trimError]
  have hm := ht.total hy hr hR (bad_subset n) (by have := h.large; omega)
  exact h.build_full priced_sparse (bad_subset n) ht hr hR hm (by norm_num)

theorem BlockThin.both {θ : ℝ} {P Q : ℕ → Prop} (hp : BlockThin θ P) (hq : BlockThin θ Q) :
    BlockThin θ (fun n => P n ∧ Q n) := by
  obtain ⟨A,ha,hA⟩ := hp
  obtain ⟨B,hb,hB⟩ := hq
  refine ⟨A+B,add_pos ha hb,?_⟩
  filter_upwards [hA,hB] with X h₁ h₂
  have hs : blockBad (fun n => P n ∧ Q n) X ⊆ blockBad P X ∪ blockBad Q X := by
    intro n hn
    obtain ⟨hi,he,hf⟩ := member_block_bad.mp hn
    by_cases h : P n
    · exact mem_union.mpr (.inr (member_block_bad.mpr ⟨hi,he,fun h' => hf ⟨h,h'⟩⟩))
    exact mem_union.mpr (.inl (member_block_bad.mpr ⟨hi,he,h⟩))
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _)))
  rw [Nat.cast_add,add_mul]
  exact add_le_add h₁ h₂

def irregularRows (X : ℕ) := (Icc X (2*X)).filter fun n => ¬RowGood X n

theorem count_rows {θ : ℝ} (hθ : 1/3 < θ) :
    ∀ᶠ X : ℕ in atTop, ((irregularRows X).card:ℝ) ≤
      ((meshSize:ℝ)+2)*2*(X:ℝ)^θ := by
  filter_upwards [row_rare hθ (tolerance_pos twins_pos)] with X hc
  have hn : ((broadNodes (2*X)).card:ℝ) ≤ (meshSize:ℝ)+2 := by
    exact_mod_cast broad_nodes_card (2*X)
  rw [mul_assoc]
  exact (count_checks (Icc X (2*X)) (broadNodes (2*X)) (irregularRows X) (rowErrors X)
    (u := tolerance*x X) (C := 2*x X ^ θ)
    (fun U => hc (broadD X) U _ (broad_weight_abs X)) (fun _ h => mem_filter.mp h)).trans
    (mul_le_mul_of_nonneg_right hn (by unfold x; positivity))

theorem broad_blocks {θ : ℝ} (hθ : 1/3 < θ) :
    BlockThin θ (fun n => UpperOn n (reflected n) broadLocal broadError) := by
  refine ⟨1+((meshSize:ℝ)+2)*2,by positivity,?_⟩
  filter_upwards [count_rows hθ,broad_intervals twins_pos,eventually_ge_atTop 1] with X hc hd hx
  have hs : blockBad (fun n => UpperOn n (reflected n) broadLocal broadError) X ⊆
      insert X (irregularRows X) := by
    intro n hn
    obtain ⟨hi,_,hf⟩ := member_block_bad.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    rcases h₁.eq_or_lt with h|h
    · exact mem_insert.mpr (Or.inl h.symm)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hi,fun hr => hf (hd n h h₂ hr)⟩))
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_insert_le _ _)))
  rw [Nat.cast_add,Nat.cast_one]
  have h₀ := Real.one_le_rpow (Nat.one_le_cast.mpr hx) (show 0 ≤ θ by linarith)
  linarith only [h₀,hc]

theorem broad_combined {θ : ℝ} (hθ : 1/3 < θ) :
    BlockThin θ (fun n => DensePairs n ∧ UpperOn n (bad n) (broadLocal-1) trimError ∧
      Built n (bad n) (6352452/1000000)) := by
  apply ((third_regular hθ).both (broad_blocks hθ)).transfer
  filter_upwards [prepared] with n h he hp
  have hy : 0 ≤ scale n := by linarith only [(h he).big]
  exact ⟨hp.1.1,broad_bad hy hp.2 hp.1.1,(h he).broad hp.1.1 hp.2⟩

/-- 原题的平移费用在例外集之外可取 6.352452，仍可同时要求最小配额与正差互异。 -/
theorem broad_almost_all {θ : ℝ} (hθ : 1/3 < θ) :
    PowerThin θ (fun n => Built n (bad n) (6352452/1000000)) :=
  ((broad_combined hθ).global_bound (by linarith)).weaken fun _ h => h.2.2

end
end ExceptionalSetResearch.RoughShift
