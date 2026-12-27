import Conjectures.Goldbach.RoughShiftExceptionalSet.Part024
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part004
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part007
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part021
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part013
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part016

/-! 用两个前缀的差覆盖任意半开区间，去掉反射素数的对数权。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
noncomputable section

def rowEntries (U n : ℕ) := (Icc 1 (n-1)).filter fun m => m ≤ U
def rowTerm (D n : ℕ) (w : ℕ → ℝ) (m : ℕ) := rowValue D w m * vonMangoldt (n-m)

theorem rowPrime_eq (D U n : ℕ) (w : ℕ → ℝ) :
    rowPrime D U n w = ∑ m ∈ rowEntries U n, rowTerm D n w m := by
  rw [rowPrime,addCount_as_Icc le_rfl,Complex.re_sum,rowEntries,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  unfold rowCut vM rowTerm
  split <;> simp

theorem row_between {D U V n a b : ℕ} {w : ℕ → ℝ} {Q : ℝ}
    (hw : ∀ m : ℕ, 0 < m → 0 ≤ rowValue D w m)
    (hr : ∀ m ∈ rough n, 1 ≤ rowValue D w m)
    (hVU : V ≤ U) (ha : V ≤ a-1) (hb : min b n ≤ U) (hq : 1 ≤ Q) :
    ((slice (reflected n) a b).card:ℝ) * log Q ≤
      rowPrime D U n w - rowPrime D V n w + Q * log Q := by
  let S := slice (reflected n) a b
  have hs : S ⊆ reflected n := filter_subset _ _
  have hsub : rowEntries V n ⊆ rowEntries U n := by
    intro m hm
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨h,h'.trans hVU⟩
  have ht : ∑ m ∈ S, rowTerm D n w m ≤ rowPrime D U n w - rowPrime D V n w := by
    rw [rowPrime_eq,rowPrime_eq,← sum_sdiff_eq_sub hsub]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      have h := rough_range (mem_filter.mp (hs hm)).1
      have h' := (mem_filter.mp hm).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩,?_⟩
      intro hV
      have h'' : m ≤ V := (mem_filter.mp hV).2
      omega
    · intro m hm _
      have h₀ := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).1
      exact mul_nonneg (hw m h₀) vonMangoldt_nonneg
  have hq' := mul_le_mul_of_nonneg_right (reflected_small hs (zero_le_one.trans hq))
    (log_nonneg hq)
  apply le_trans _ (add_le_add ht hq')
  simp only [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm₁,hm₂⟩ := mem_filter.mp (hs hm)
  have h := rough_range hm₁
  split
  · exact le_add_of_nonneg_left (mul_nonneg (hw m (by omega)) vonMangoldt_nonneg)
  · rename_i hq₁
    rw [rowTerm,vonMangoldt_apply_prime hm₂,add_zero]
    have hl := log_le_log (zero_lt_one.trans_le hq) (le_of_not_ge hq₁)
    exact hl.trans (le_mul_of_one_le_left ((log_nonneg hq).trans hl) (hr m hm₁))

end
end ExceptionalSetResearch.RoughShift

/-! 在一个固定网格上要求行误差小。先换到目标自身的对数，再作差。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section

def rowErrors (X U n : ℕ) := rowDeviation X (broadD X) U (broadWeight X) n
def RowGood (X n : ℕ) : Prop :=
  ∀ U ∈ broadNodes (2*X), |rowErrors X U n| ≤ tolerance*x X

def prefixRow (X U n : ℕ) := rowPrime (broadD X) U n (broadWeight X)
def densityRow (X n : ℕ) := rowMain (broadD X) n (broadWeight X)

def RowAccurate (X n : ℕ) : Prop :=
  ∀ U ∈ broadNodes (2*X),
    |log n * (prefixRow X U n - (min U (n-1):ℕ) * densityRow X n)| ≤ 2*tolerance*x X

theorem row_accurate (ht : 0 < twins) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2*X), RowGood X n → RowAccurate X n := by
  filter_upwards [row_control (tolerance_pos ht),eventually_ge_atTop 1] with X hc hx n hn hg U hu
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hn₁ := hx.trans h₁
  have hm := hc n hn₁ h₂ U _ (broad_weight_abs X) (hg U hu)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hl : log n ≤ L X := by
    unfold L
    exact (log_le_log (zero_lt_one.trans_le hp)
      (show (n:ℝ) ≤ 2*x X by unfold x; exact_mod_cast h₂)).trans (le_add_of_nonneg_left zero_le_one)
  rw [← mul_sub,abs_mul,abs_of_nonneg ((log_nonneg hp).trans hl)] at hm
  rw [abs_mul,abs_of_nonneg (log_nonneg hp)]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hm

theorem row_subtraction {X n U V : ℕ} (h : RowAccurate X n)
    (hU : U ∈ broadNodes (2*X)) (hV : V ∈ broadNodes (2*X)) (hVU : V ≤ U)
    (hd : log n * densityRow X n ≤ broadRate * singular n) :
    log n * (prefixRow X U n - prefixRow X V n) ≤
      (((min U (n-1):ℕ):ℝ) - ((min V (n-1):ℕ):ℝ)) * (broadRate * singular n) +
        4*tolerance*x X := by
  have hm := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr
    (Nat.cast_le.mpr (min_le_min_right (n-1) hVU) : ((min V (n-1):ℕ):ℝ) ≤ ((min U (n-1):ℕ):ℝ)))
  linarith only [hm,(abs_le.mp (h U hU)).2,(abs_le.mp (h V hV)).1]

def smallRow (n : ℕ) := (n:ℝ)^(1-slack)

theorem smallRow_err (ht : 0 < twins) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ smallRow n ∧
      log n * (smallRow n * log (smallRow n)) ≤ 1/meshSize*n*singular n := by
  filter_upwards [eventually_pow_log slack_pos zero_lt_one (tolerance_pos ht) 2,
    eventually_ge_atTop 1] with n h hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_nonneg h₁
  have hp := mesh_pos
  unfold smallRow
  refine ⟨one_le_rpow h₁ (by norm_num [slack]),?_⟩
  rw [log_rpow (zero_lt_one.trans_le h₁)]
  have hs : tolerance*n ≤ 1/meshSize*n*singular n := by
    unfold tolerance
    field_simp
    linarith only [singular_ge ht n,ht]
  apply le_trans _ hs
  linarith only [h,mul_nonneg slack_pos.le
    (show 0 ≤ (n:ℝ)^(1-slack) * (log n)^2 by positivity)]

end
end ExceptionalSetResearch.RoughShift

/-! 整个反射区间的计数上界。这里保留了所有反射素数，包括整除目标的素数。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real RoughShiftExceptionalLibrary.Goldbach
noncomputable section

def broadLocal : ℝ := 3526667/1000000
def broadError : ℝ := 30/meshSize

theorem broad_arith {n : ℕ} {T B : ℝ} (ht : 0 < twins) (hn : 2 ≤ n)
    (hB : 0 ≤ B) (h : T * ((1-slack)*log n) * log n ≤
      (B+6/meshSize*n) * (broadRate * singular n) + 5/meshSize*n*singular n +
        1/meshSize*n*singular n) :
    (n:ℝ)*T ≤ (broadLocal*B+broadError*n)*scale n := by
  have hs := singular_pos ht n
  have hl := log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  have h₁ : (B+6/meshSize*n) * broadRate + 5/meshSize*n + 1/meshSize*n ≤
      (1-slack)*(broadLocal*B+broadError*n) := by
    norm_num [broadRate,broadLocal,broadError,meshSize,slack]
    linarith only [hB,Nat.cast_nonneg (α := ℝ) n]
  have h₂ : T * ((1-slack)*log n) * log n ≤ (1-slack)*(broadLocal*B+broadError*n)*singular n :=
    by linarith only [h,mul_le_mul_of_nonneg_right h₁ hs.le]
  rw [scale_eq,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (log n)^2)]
  apply le_of_mul_le_mul_right _ (by norm_num [slack] : 0 < 1-slack)
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]

theorem broad_interval {X n : ℕ} (ht : 0 < twins) (hn : meshSize ≤ n) (hx : Shell (2*X) n)
    (h : RowAccurate X n) (hc : BroadCover X n)
    (hd : log n * densityRow X n ≤ broadRate * singular n)
    (hq : 1 ≤ smallRow n ∧ log n * (smallRow n * log (smallRow n)) ≤ 1/meshSize*n*singular n) :
    UpperOn n (reflected n) broadLocal broadError := by
  have hn₂ : 2 ≤ n := (show 2 ≤ meshSize by decide).trans hn
  have hnp : 1 < (n:ℝ) := by exact_mod_cast hn₂
  have hl := log_pos hnp
  have hr : 0 ≤ broadRate * singular n := mul_nonneg (by norm_num [broadRate]) (singular_pos ht n).le
  have ht' : 4*tolerance*x X ≤ 5/meshSize*n*singular n := by
    have he := tolerance_small ht hx
    push_cast at he
    unfold x
    linarith only [he,mul_nonneg (tolerance_pos ht).le (Nat.cast_nonneg X)]
  intro a b
  obtain ⟨U,hU,V,hV,hVU,ha,hb,hg⟩ := row_nodes (a := a) (b := b) hx.2
  have h₁ := row_between hc.nonneg hc.one_le hVU ha hb hq.1
  have h₂ := row_subtraction h hU hV hVU hd
  have h₃ := mul_le_mul_of_nonneg_right (node_gap hn hx hg) hr
  have h₄ : log (smallRow n) = (1-slack)*log n := log_rpow (zero_lt_one.trans hnp) _
  apply broad_arith ht hn₂ (Nat.cast_nonneg _)
  rw [← h₄]
  unfold prefixRow at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,h₂,h₃,hq.2,ht']

theorem broad_intervals (ht : 0 < twins) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X < n → n ≤ 2*X → RowGood X n →
      UpperOn n (reflected n) broadLocal broadError := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smallRow_err ht)
  filter_upwards [row_accurate ht,broad_cover,broad_main ht,eventually_ge_atTop meshSize,
    eventually_ge_atTop N] with X ha hc hd hm hX n hn h₂ hg
  have hi := mem_Icc.mpr ⟨hn.le,h₂⟩
  exact broad_interval ht (hm.trans hn.le) ⟨by omega,h₂⟩ (ha _ hi hg)
    (hc n hn.le) (hd n hi) (hN n (hX.trans hn.le))

theorem broad_bad {n : ℕ} (hy : 0 ≤ scale n)
    (hu : UpperOn n (reflected n) broadLocal broadError) (hd : DensePairs n) :
    UpperOn n (bad n) (broadLocal-1) trimError := by
  intro a b
  have hh := hu a (min b n)
  rw [← split_slice,Nat.cast_add] at hh
  have he : slice (bad n) a b = slice (bad n) a (min b n) := by
    ext m
    simp only [slice,mem_filter,lt_min_iff]
    exact ⟨fun ⟨hm,h₁,h₂⟩ =>
      ⟨hm,h₁,h₂,(rough_range (mem_filter.mp hm).1).2⟩,fun ⟨hm,h₁,h₂,_⟩ => ⟨hm,h₁,h₂⟩⟩
  rw [he]
  have hv := hd a (min b n) (min_le_right ..)
  have ht : ((min b n-a:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have hp : broadError+edgeLoss ≤ trimError := by norm_num [edgeLoss,meshSize,broadError,trimError]
  have hk : 0 ≤ broadLocal - 1 := by norm_num [broadLocal]
  linarith only [hv,hh,mul_le_mul_of_nonneg_right hp (mul_nonneg (Nat.cast_nonneg n) hy),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hk hy)]

end
end ExceptionalSetResearch.RoughShift
