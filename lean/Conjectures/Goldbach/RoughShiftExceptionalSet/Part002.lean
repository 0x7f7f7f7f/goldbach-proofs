import Conjectures.Goldbach.RoughShiftExceptionalSet.Part001
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! 连续平移的代价等于三角权差分和。展开时区分相同元素与不同元素。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

theorem overlap_diag (B : Finset ℕ) (a : ℕ) :
    overlap B a a = (B.card : ℝ) := by
  rw [overlap, card_filter, sum_product]
  simp

theorem overlap_comm (B : Finset ℕ) (a b : ℕ) : overlap B a b = overlap B b a := by
  simp only [overlap, card_filter, sum_product]
  rw [sum_comm]
  simp only [eq_comm]

theorem cost_diag (B A : Finset ℕ) :
    cost B A + (A.card : ℝ) * B.card = ∑ a ∈ A, ∑ b ∈ A, overlap B a b := by
  rw [cost, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  exact (congrArg (fun z : ℝ => (∑ b ∈ A.erase a, overlap B a b) + z)
    (overlap_diag B a).symm).trans (sum_erase_add _ _ ha)

/-- 交换两个集合后，非对角条件也交换，剩余总价不变。 -/
theorem cost_comm (B A : Finset ℕ) : cost B A = cost A B := by
  have aux (U V : Finset ℕ) : ∑ a ∈ U, ∑ b ∈ U, overlap V a b =
      ∑ ab ∈ U ×ˢ U, ∑ uv ∈ V ×ˢ V,
        if uv.1 + ab.1 = uv.2 + ab.2 then (1 : ℝ) else 0 := by
    rw [sum_product]
    simp only [overlap,card_filter]
    push_cast
    rfl
  apply add_right_cancel (b := (A.card : ℝ) * B.card)
  rw [cost_diag, mul_comm (A.card : ℝ), cost_diag, aux, aux, sum_comm]
  apply sum_congr rfl
  intro uv _
  apply sum_congr rfl
  intro ab _
  simp only [add_comm]

def gap (a b : ℕ) := (a - b) + (b - a)

theorem range_overlap (h a b : ℕ) :
    overlap (range h) a b = ((h - gap a b : ℕ) : ℝ) := by
  unfold overlap gap
  congr 1
  symm
  conv_lhs => rw [← card_range (h - (a - b + (b - a)))]
  refine card_bij (fun t _ => (t + (b-a), t + (a-b))) ?_ ?_ ?_
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_filter,mem_product,mem_range]
    omega
  · intro t _ u _ hu
    have := (Prod.mk.inj hu).1
    omega
  · rintro ⟨u,v⟩ huv
    simp only [mem_filter,mem_product,mem_range] at huv
    refine ⟨u - (b - a), mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def triangle (B : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ B.erase u, ((h - gap u v : ℕ) : ℝ)

theorem cost_range (B : Finset ℕ) (h : ℕ) :
    cost B (range h) = triangle B h := by
  rw [cost_comm]
  simp only [cost,triangle,range_overlap]

theorem triangle_le (B : Finset ℕ) (h : ℕ) :
    triangle B h ≤ (h : ℝ) * B.card * ((B.card : ℝ) - 1) := by
  unfold triangle
  calc
    _ ≤ ∑ u ∈ B, ∑ _v ∈ B.erase u, (h : ℝ) := by
      exact sum_le_sum fun u _ => sum_le_sum fun v _ => Nat.cast_le.mpr (Nat.sub_le _ _)
    _ = ∑ _u ∈ B, ((B.card : ℝ) - 1) * h := by
      apply sum_congr rfl
      intro u hu
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hu,
        Nat.cast_sub (show 1 ≤ B.card from card_pos.mpr ⟨u,hu⟩), Nat.cast_one]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem full_criterion {N : ℕ} {Y : ℝ} {B : Finset ℕ} :
    Fits N Y B (pool N) ↔
      10 * (N : ℝ) ≤ ((N / 100 + 1 : ℕ) : ℝ) * Y ∧
      (N : ℝ) * triangle B (N / 100 + 1) ≤ 10 * (((N / 100 + 1 : ℕ) : ℝ) * Y)^2 := by
  have h : ∀ a ∈ pool N, 100 * a ≤ N := fun _ ha => mem_pool.mp ha
  rw [Fits, and_iff_right h, pool, card_range, cost_range]

end
end ExceptionalSetResearch.RoughShift

/-! 平移和的整数重数。第一、二矩沿用研究台 RoughShiftCertificate.Energy 的展开，
另外保留每一点的整性和每一滑动窗口的准确端点。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def support (N : ℕ) : Finset ℕ := range (N + N / 100)

def hits (B A : Finset ℕ) (j : ℕ) : ℕ :=
  ((A ×ˢ B).filter (fun au => au.2 + au.1 = j)).card

def window (B : Finset ℕ) (h j : ℕ) :=
  B.filter (fun u => j + 1 - h ≤ u ∧ u < j + 1)

theorem hits_range (B : Finset ℕ) (h j : ℕ) :
    hits B (range h) j = (window B h j).card := by
  symm
  refine card_bij (fun u _ => (j-u,u)) ?_ ?_ ?_
  · intro u hu
    simp only [window,mem_filter] at hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),hu.1⟩,
      by dsimp; omega⟩
  · intro u _ v _ he
    exact (Prod.mk.inj he).2
  · rintro ⟨a,u⟩ hau
    simp only [mem_filter,mem_product,mem_range] at hau
    exact ⟨u,mem_filter.mpr ⟨hau.1.2,by omega⟩,Prod.ext (by dsimp; omega) rfl⟩

theorem hit_moments {N : ℕ} {B A : Finset ℕ} (hb : ∀ u ∈ B, u < N)
    (ha : ∀ a ∈ A, 100*a ≤ N) :
    (∑ j ∈ support N, (hits B A j : ℝ)) = (A.card : ℝ) * B.card ∧
    (∑ j ∈ support N, (hits B A j : ℝ)^2) = cost B A + (A.card : ℝ) * B.card := by
  have mem (a : ℕ) (ha' : a ∈ A) (u : ℕ) (hu : u ∈ B) : u+a ∈ support N :=
    mem_range.mpr (by have := ha a ha'; have := hb u hu; omega)
  have hj (j : ℕ) : (hits B A j : ℝ) =
      ∑ a ∈ A, ∑ u ∈ B, if u + a = j then (1:ℝ) else 0 := by
    rw [hits,card_filter,sum_product]
    push_cast
    rfl
  simp_rw [hj]
  constructor
  · rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha' => ?_
    rw [sum_comm]
    simp [sum_ite_eq,filter_eq_self.mpr (mem a ha')]
  · rw [cost_diag]
    simp_rw [pow_two,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha' => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [overlap,card_filter,sum_product,sum_comm]
    push_cast
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single_of_mem (u+a) (mem a ha' u hu)]
    · simp [eq_comm]
    · intro j _ hj'
      simp [Ne.symm hj']

/-- 相邻整数之间没有可能的重数。参数允许对不同门槛复用。 -/
theorem hit_chord (r d : ℕ) :
    2 * (d:ℝ) * r ≤ (r:ℝ)^2 - r + d * ((d:ℝ) + 1) := by
  have hp : 0 ≤ ((r:ℝ)-d) * ((r:ℝ)-((d:ℝ)+1)) := by
    rcases Nat.lt_or_ge d r with h|h
    · have le : (d:ℝ) + 1 ≤ r := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have le : (r:ℝ) ≤ d := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith

theorem cost_lower {N : ℕ} {B A : Finset ℕ} (hb : ∀ u ∈ B, u < N)
    (ha : ∀ a ∈ A, 100*a ≤ N) (d : ℕ) :
    2 * (d:ℝ) * ((A.card:ℝ) * B.card) ≤
      cost B A + (support N).card * ((d:ℝ) * (d+1)) := by
  have hl := sum_le_sum (s := support N) (fun j _ => hit_chord (hits B A j) d)
  obtain ⟨hm,hq⟩ := hit_moments hb ha
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,hm,hq,sum_const,nsmul_eq_mul] at hl
  linarith only [hl]

theorem cost_upper {N : ℕ} {B A : Finset ℕ} {U : ℝ} (hb : ∀ u ∈ B, u < N)
    (ha : ∀ a ∈ A, 100*a ≤ N) (hu : ∀ j ∈ support N, (hits B A j:ℝ) ≤ U) :
    cost B A ≤ (U-1) * ((A.card:ℝ) * B.card) := by
  obtain ⟨hm,hq⟩ := hit_moments hb ha
  have hl := sum_le_sum (s := support N) (fun j hj =>
    mul_le_mul_of_nonneg_right (hu j hj) (Nat.cast_nonneg (α := ℝ) (hits B A j)))
  simp only [← pow_two,← mul_sum,hm,hq] at hl
  linarith only [hl]

theorem pool_cost_upper {N : ℕ} {B : Finset ℕ} {U : ℝ} (hb : ∀ u ∈ B, u < N)
    (hu : ∀ j ∈ support N, ((window B (N/100+1) j).card:ℝ) ≤ U) :
    cost B (pool N) ≤ (U-1) * (((pool N).card:ℝ) * B.card) := by
  apply cost_upper hb (fun _ h => mem_pool.mp h)
  simpa only [pool,hits_range] using hu

end
end ExceptionalSetResearch.RoughShift

/-! 把同一剩余类在任意两端点的误差，转成反射区间上的带权筛上界。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset ArithmeticFunction
noncomputable section

def progression (N d X : ℕ) : ℝ :=
  ∑ p ∈ (range (X+1)).filter (fun p => p % d = N % d), vonMangoldt p

def APControl (N : ℕ) (E : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ N → N.Coprime d →
    ∀ X : ℕ, X ≤ N → |progression N d X - (X:ℝ) / d.totient| ≤ E

def moduli (D : ℕ) := (Icc 1 D).filter Odd

def density (D : ℕ) (w : ℕ → ℝ) : ℝ := ∑ d ∈ moduli D, w d / (d.totient : ℝ)

def cover (D : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ moduli D, if d ∣ m then w d else 0

/-- 非零筛权支撑在与 N 互素的模数上。逐点上界也包括含平方因子的输入。 -/
structure Majorant (N D : ℕ) (w : ℕ → ℝ) : Prop where
  small : ∀ d ∈ moduli D, |w d| ≤ 1
  coprime : ∀ d ∈ moduli D, w d ≠ 0 → N.Coprime d
  nonneg : ∀ m : ℕ, 0 < m → 0 ≤ cover D w m
  one_le : ∀ m ∈ rough N, 1 ≤ cover D w m

def weighted (N D : ℕ) (w : ℕ → ℝ) (p : ℕ) : ℝ :=
  vonMangoldt p * cover D w (N-p)

theorem progression_band {N x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) (d : ℕ) :
    (∑ p ∈ Ico (x+1) (y+1), if d ∣ N-p then vonMangoldt p else 0) =
      progression N d y - progression N d x := by
  simp only [progression,sum_filter]
  rw [← sum_Ico_eq_sub _ (Nat.succ_le_succ hxy)]
  refine sum_congr rfl fun p hp => ?_
  have hpn : p ≤ N := by have := mem_Ico.mp hp; omega
  have hiff : d ∣ N-p ↔ p % d = N % d := (Nat.modEq_iff_dvd' hpn).symm
  simp only [hiff]

theorem weighted_band {N D x y : ℕ} {w : ℕ → ℝ} (hxy : x ≤ y) (hy : y ≤ N) :
    ∑ p ∈ Ico (x+1) (y+1), weighted N D w p =
      ∑ d ∈ moduli D, w d * (progression N d y - progression N d x) := by
  simp only [weighted,cover,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← progression_band hxy hy,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : d ∣ N-p <;> simp [h,mul_comm]

theorem weighted_upper {N D x y : ℕ} {w : ℕ → ℝ} {E : ℝ}
    (hxy : x ≤ y) (hy : y ≤ N) (hd : D ≤ N) (hE : 0 ≤ E)
    (hap : APControl N E) (hw : Majorant N D w) :
    ∑ p ∈ Ico (x+1) (y+1), weighted N D w p ≤
      ((y:ℝ)-x) * density D w + 2 * D * E := by
  rw [weighted_band hxy hy]
  have card : ((moduli D).card:ℝ) ≤ D := by
    exact_mod_cast (show (moduli D).card ≤ D by
      simpa [Nat.card_Icc,moduli] using card_filter_le (Icc 1 D) Odd)
  calc
    _ ≤ ∑ d ∈ moduli D, (((y:ℝ)-x) * (w d / (d.totient:ℝ)) + 2*E) := by
      refine sum_le_sum fun d h => ?_
      by_cases hn : w d = 0
      · simp [hn,hE]
      have hm := mem_Icc.mp (mem_filter.mp h).1
      have ha := hap d hm.1 (hm.2.trans hd) (hw.coprime d h hn)
      have hb := abs_sub_le (progression N d y - (y:ℝ)/d.totient) 0
        (progression N d x - (x:ℝ)/d.totient)
      rw [sub_zero,zero_sub,abs_neg] at hb
      have hc := hb.trans (add_le_add (ha y hy) (ha x (hxy.trans hy)))
      have hu := mul_le_mul (hw.small d h) hc (abs_nonneg _) zero_le_one
      rw [← abs_mul,one_mul] at hu
      have hz := (le_abs_self _).trans hu
      simp only [div_eq_mul_inv] at hz ⊢
      linarith only [hz]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,density]
      linarith only [mul_le_mul_of_nonneg_right card hE]

end
end ExceptionalSetResearch.RoughShift

/-! 把研究台的单个端点估计统一到同一个 N，包含 0 与 1。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset ArithmeticFunction Real
noncomputable section

def ProgressionInput (c : ℝ) : Prop :=
  ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
    |progression a q X - (X:ℝ) / q.totient| ≤
      c * sqrt (X:ℝ) * log (2 * (q:ℝ) * X) ^ 2

def budget (c : ℝ) (N : ℕ) : ℝ := 1 + 9 * c * sqrt (N:ℝ) * log (N:ℝ)^2

theorem budget_one {c : ℝ} (hc : 0 < c) (N : ℕ) : 1 ≤ budget c N := by
  unfold budget
  exact le_add_of_nonneg_right (by positivity)

theorem apControl_of_estimate {c : ℝ} (hc : 0 < c) (h : ProgressionInput c)
    {N : ℕ} (hn : 2 ≤ N) : APControl N (budget c N) := by
  intro d hd hdN hcop X hX
  by_cases h2 : 2 ≤ X
  · have nd : (1:ℝ) ≤ d := by exact_mod_cast hd
    have nx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have nn : (2:ℝ) ≤ N := by exact_mod_cast hn
    have hlow : 1 ≤ 2 * (d:ℝ) * X :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) nd) nx
    have hhigh : 2 * (d:ℝ) * X ≤ (N:ℝ)^3 := by
      rw [pow_succ,sq]
      exact mul_le_mul (mul_le_mul nn (Nat.cast_le.mpr hdN) (by positivity) (by positivity))
        (Nat.cast_le.mpr hX) (by positivity) (by positivity)
    have hlog := log_le_log (zero_lt_one.trans_le hlow) hhigh
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hsq := pow_le_pow_left₀ (log_nonneg hlow) hlog 2
    have hrt := sqrt_le_sqrt (Nat.cast_le.mpr hX)
    apply (h d N X hd hcop h2).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hrt hc.le) hsq
      (sq_nonneg _) (by positivity)).trans
    unfold budget
    linarith
  · have ht : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
    have hx : (X:ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
    have hz : progression N d X = 0 := by
      have hx' : X = 0 ∨ X = 1 := by omega
      rcases hx' with rfl|rfl <;> simp [progression,sum_filter,sum_range_succ]
    rw [hz,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    exact ((div_le_self (Nat.cast_nonneg _) ht).trans hx).trans (budget_one hc N)

end
end ExceptionalSetResearch.RoughShift

/-! 筛限、筛层数与去权门槛。层数指数严格小于二分之一。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real
noncomputable section

def twins : ℝ :=
  ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1:ℝ)-1)^2 else 1

def correction (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1) / ((p:ℝ)-2)

def singular (N : ℕ) : ℝ := 2 * twins * correction N

theorem scale_eq (N : ℕ) : scale N = singular N * N / log (N:ℝ)^2 := rfl

theorem correction_ge (N : ℕ) : 1 ≤ correction N := by
  refine one_le_prod₀ ?_
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith)).mpr (by linarith)

theorem singular_ge (ht : 0 < twins) (N : ℕ) : 2 * twins ≤ singular N :=
  le_mul_of_one_le_right (by positivity) (correction_ge N)

theorem singular_pos (ht : 0 < twins) (N : ℕ) : 0 < singular N :=
  lt_of_lt_of_le (by positivity) (singular_ge ht N)

def alpha : ℝ := 50 / 309
def slack : ℝ := 1 / 100000000
def param : ℝ := 3089999 / 1000000
def expo : ℝ := alpha * param
def level (N : ℕ) : ℕ := ⌈(N:ℝ) ^ expo⌉₊
def cutoff (N : ℕ) : ℕ := ⌊(N:ℝ) ^ (alpha - slack)⌋₊
def gate (N : ℕ) : ℝ := (N:ℝ) ^ (1 - slack)
def allowance : ℝ := 1 / 100000000000

theorem slack_pos : 0 < slack := by norm_num [slack]
theorem allowance_pos : 0 < allowance := by norm_num [allowance]
theorem expo_pos : 0 < expo := by norm_num [expo,alpha,param]
theorem expo_margin : expo + 1/2 < 1 - slack := by norm_num [expo,alpha,param,slack]

theorem level_tendsto : Tendsto level atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop expo_pos).comp tendsto_natCast_atTop_atTop)

theorem cutoff_tendsto : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (show 0 < alpha-slack by norm_num [alpha,slack])).comp
      tendsto_natCast_atTop_atTop)

theorem level_le {N : ℕ} (hn : 1 ≤ N) : level N ≤ N := by
  apply Nat.ceil_le.mpr
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h (show expo ≤ 1 by
    norm_num [expo,alpha,param])

theorem level_le_twice {N : ℕ} (hn : 1 ≤ N) : (level N:ℝ) ≤ 2 * (N:ℝ)^expo := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hu := Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg N) expo)
  unfold level
  linarith only [hu,one_le_rpow h expo_pos.le]

theorem cutoff_lt {N : ℕ} (hn : 2 ≤ N) :
    (cutoff N:ℝ) < (N:ℝ)^alpha := by
  have h : (1:ℝ) < N := by exact_mod_cast hn
  exact (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) _)).trans_lt
    (rpow_lt_rpow_of_exponent_lt h (sub_lt_self _ slack_pos))

theorem cutoff_level {N : ℕ} (hn : 2 ≤ N) :
    cutoff N < level N ∧ cutoff N < ⌈(level N:ℝ)^(1/param)⌉₊ := by
  have h : (1:ℝ) < N := by exact_mod_cast hn
  have hlev : (N:ℝ)^expo ≤ level N := Nat.le_ceil _
  constructor
  · apply Nat.cast_lt (α := ℝ) |>.mp
    exact (cutoff_lt hn).trans_le
      ((rpow_le_rpow_of_exponent_le h.le (show alpha ≤ expo by
        norm_num [expo,alpha,param])).trans hlev)
  · apply Nat.lt_ceil.mpr
    have hpow := rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg N) _) hlev
      (show 0 ≤ 1/param by norm_num [param])
    rw [← rpow_mul (Nat.cast_nonneg _),show expo*(1/param) = alpha by
      norm_num [expo,alpha,param]] at hpow
    exact (cutoff_lt hn).trans_le hpow

theorem log_cutoff_lower : ∀ᶠ N : ℕ in atTop,
    (alpha-2*slack) * log N ≤ log (cutoff N) := by
  have hp := (tendsto_rpow_atTop slack_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2] with N h hn
  change (2:ℝ) ≤ (N:ℝ)^slack at h
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have h₁ := one_le_rpow hn'.le (show 0 ≤ alpha-2*slack by norm_num [alpha,slack])
  have h₂ := mul_le_mul_of_nonneg_left h (zero_le_one.trans h₁)
  rw [← rpow_add np,show alpha-2*slack+slack = alpha-slack by ring] at h₂
  have h₃ : (N:ℝ)^(alpha-2*slack) ≤ (cutoff N:ℝ) := by
    unfold cutoff
    linarith only [h₁,h₂,Nat.lt_floor_add_one ((N:ℝ)^(alpha-slack))]
  rw [← log_rpow np]
  exact log_le_log (rpow_pos_of_pos np _) h₃

theorem gate_one {N : ℕ} (hn : 1 ≤ N) : 1 ≤ gate N :=
  one_le_rpow (by exact_mod_cast hn) (by norm_num [slack])

theorem gate_log {N : ℕ} (hn : 0 < N) : log (gate N) = (1-slack) * log N :=
  log_rpow (by positivity) _

end
end ExceptionalSetResearch.RoughShift
