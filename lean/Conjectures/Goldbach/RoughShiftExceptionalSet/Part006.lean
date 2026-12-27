import Conjectures.Goldbach.RoughShiftExceptionalSet.Part002
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part004
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part005

/-! 保留逐个 N 的量词。固定幂次的对数损失由严格的指数余量吸收。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real
noncomputable section

theorem eventually_pow_log {a K ε : ℝ} (ha : 0 < a) (hk : 0 < K) (he : 0 < ε) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * (N:ℝ)^(1-a) * (log N)^m ≤ ε * N := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m:ℝ) ha).bound (div_pos he hk)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,eventually_ge_atTop 2] with N h hn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have hp := log_pos hn'
  simp only [Real.norm_eq_abs,rpow_natCast,abs_of_pos (pow_pos hp m),
    abs_of_pos (rpow_pos_of_pos np a)] at h
  have u := mul_le_mul_of_nonneg_left h (rpow_pos_of_pos np (1-a)).le
  have v : (N:ℝ)^(1-a)*(N:ℝ)^a = N := by
    rw [← rpow_add np,sub_add_cancel,rpow_one]
  have w := mul_le_mul_of_nonneg_left u hk.le
  have eq : K * ((N:ℝ)^(1-a)*(ε / K * (N:ℝ)^a)) = ε*N := by
    calc
      _ = ε * ((N:ℝ)^(1-a)*(N:ℝ)^a) := by field_simp
      _ = _ := by rw [v]
  linarith only [w,eq]

theorem scale_large (ht : 0 < twins) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, K ≤ scale N := by
  have h := eventually_pow_log (a := 1) zero_lt_one hk (show 0 < 2*twins by positivity) 2
  filter_upwards [h,eventually_ge_atTop 2] with N hN hn
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  simp only [sub_self,rpow_zero,mul_one] at hN
  rw [scale_eq,le_div_iff₀ (sq_pos_of_pos hl)]
  exact hN.trans (mul_le_mul_of_nonneg_right (singular_ge ht N) (Nat.cast_nonneg _))

theorem large_log : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

theorem finite_error {c : ℝ} (hc : 0 < c) {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ log N) :
    2 * (level N:ℝ) * budget c N + gate N * log (gate N) ≤
      (4*(1+9*c)+1) * gate N * log N ^ 2 := by
  have nx : (1:ℝ) < N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have lp : 0 < log N := log_pos nx
  have rs : 1 ≤ sqrt (N:ℝ) := one_le_sqrt.mpr nx.le
  have ls : 1 ≤ log N ^ 2 := one_le_pow₀ hl
  have he : budget c N ≤ (1+9*c)*sqrt (N:ℝ)*log N^2 := by
    unfold budget
    linarith only [one_le_mul_of_one_le_of_one_le rs ls]
  have hd : (level N:ℝ) * sqrt (N:ℝ) ≤ 2 * gate N := by
    refine (mul_le_mul_of_nonneg_right (level_le_twice (by omega : 1 ≤ N)) (sqrt_nonneg _)).trans ?_
    rw [sqrt_eq_rpow,mul_assoc,← rpow_add np]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le nx.le expo_margin.le)
      (by norm_num)
  have hl' : log (gate N) ≤ log N^2 := by
    rw [gate_log (by omega)]
    nlinarith only [hl,mul_pos slack_pos lp]
  have hg : 0 ≤ gate N := zero_le_one.trans (gate_one (by omega))
  have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (level N))
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (1+9*c)*log N^2 by positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl' hg]

theorem error_small (ht : 0 < twins) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      2 * (level N:ℝ) * budget c N + gate N * log (gate N) ≤
        allowance * scale N * log (gate N) := by
  have ht' := eventually_pow_log slack_pos (show 0 < 4*(1+9*c)+1 by positivity)
    (mul_pos allowance_pos ht) 3
  filter_upwards [ht',large_log,eventually_ge_atTop 2] with N h hl hn
  have nx : (1:ℝ) < N := by exact_mod_cast hn
  have lp := log_pos nx
  have hs : twins ≤ singular N * (1-slack) := by
    have hhalf : 1/2 ≤ 1-slack := by norm_num [slack]
    linarith only [singular_ge ht N,
      mul_le_mul_of_nonneg_left hhalf (singular_pos ht N).le]
  apply (finite_error hc hn hl).trans
  rw [scale_eq,gate_log (by omega)]
  have eq : allowance * (singular N * N / log N ^ 2) * ((1-slack) * log N) =
      allowance * (singular N * (1-slack)) * N / log N := by
    field_simp
  rw [eq,le_div_iff₀ lp]
  change (4*(1+9*c)+1) * gate N * log N ^ 3 ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs allowance_pos.le)
    (Nat.cast_nonneg (α := ℝ) N)]

end
end ExceptionalSetResearch.RoughShift

/-! 尺度记号。X 是二进区间上端，r 为四次方根，分母截到 r 的下取整。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real
noncomputable section

def root4 (X : ℕ) : ℝ := (X:ℝ)^(1/4:ℝ)
def depth (X : ℕ) := ⌊root4 X⌋₊
def ell (X : ℕ) : ℝ := log X + 2

def Shell (X N : ℕ) : Prop := X/2 < N ∧ N ≤ X

theorem root4_sq (X : ℕ) : root4 X ^ 2 = sqrt X := by
  rw [root4,sqrt_eq_rpow,← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root4_cube (X : ℕ) : root4 X ^ 3 = (X:ℝ)^(3/4:ℝ) := by
  rw [root4,← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root4_pow (X : ℕ) : root4 X ^ 4 = (X:ℝ) := by
  rw [show 4 = 2*2 from rfl,pow_mul,root4_sq,sq_sqrt (Nat.cast_nonneg _)]

theorem root4_pos {X : ℕ} (hx : 0 < X) : 0 < root4 X := by
  unfold root4
  positivity

theorem root4_one {X : ℕ} (hx : 1 ≤ X) : 1 ≤ root4 X :=
  one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem ell_one {X : ℕ} (hx : 1 ≤ X) : 1 ≤ ell X := by
  unfold ell
  linarith only [log_nonneg (by exact_mod_cast hx : 1 ≤ (X:ℝ))]

theorem root4_tendsto : Tendsto root4 atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop

theorem depth_bounds {X : ℕ} (hx : 2 ≤ root4 X) :
    0 < depth X ∧ (depth X:ℝ) ≤ root4 X ∧ root4 X ≤ 2 * (depth X:ℝ) := by
  have h₁ := Nat.floor_le (show 0 ≤ root4 X by linarith)
  have h₂ := Nat.lt_floor_add_one (root4 X)
  exact ⟨Nat.floor_pos.mpr (by linarith),h₁,by unfold depth; linarith⟩

theorem depth_le {X N : ℕ} (hx : 2 ≤ root4 X) (h : Shell X N) : depth X ≤ N := by
  have h₂ : (X:ℝ) ≤ 2*N := by exact_mod_cast (show X ≤ 2*N by unfold Shell at h; omega)
  have h₃ : 2 * root4 X ≤ root4 X ^ 4 := by
    have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 3
    linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ root4 X by linarith),hx]
  exact Nat.cast_le (α := ℝ) |>.mp (by
    linarith only [h₂,h₃,root4_pow X,(depth_bounds hx).2.1])

theorem ell_log {X : ℕ} (h : 1 ≤ log X) : ell X ≤ 3 * log X := by
  unfold ell
  linarith

theorem quartic_error {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, c * root4 X ^ 3 * ell X ^ m ≤ δ * X := by
  have hv := eventually_pow_log (a := 1/4) (by norm_num)
    (show 0 < c * 3^m by positivity) hd m
  filter_upwards [hv,large_log,eventually_ge_atTop 1] with X h hl hx
  rw [show (1:ℝ)-1/4=3/4 by norm_num,← root4_cube] at h
  apply le_trans _ h
  have hp := root4_pos hx
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (ell_one hx))
    (ell_log hl) m) (show 0 ≤ c * root4 X ^ 3 by positivity)).trans_eq
  rw [mul_pow]
  ring

theorem norm_at_depth {X : ℕ} (hx : 2 ≤ root4 X)
    (hr : ∀ q : ℕ, 0 < q → q ≤ depth X → (q:ℝ)/q.totient ≤ 2*ell X) :
    rNorm (depth X) ≤ 4 * root4 X * ell X ^ 2 := by
  apply (rNorm_bound hr).trans
  linarith only [mul_le_mul_of_nonneg_right (depth_bounds hx).2.1 (sq_nonneg (ell X))]

end
end ExceptionalSetResearch.RoughShift

/-! 截断损失在整个二进区间上一致趋零。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real
noncomputable section

def SeriesInput : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → seriesBudget N ≤ K * (N:ℝ)^(1/16:ℝ)

def RatioInput : Prop :=
  ∀ X : ℕ, 1 ≤ X → ∀ q : ℕ, 0 < q → q ≤ X → (q:ℝ)/q.totient ≤ 2 * ell X

theorem small_tail (h : SeriesInput) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, Shell X N → seriesBudget N ≤ δ * sqrt (depth X) := by
  obtain ⟨K,hk,hb⟩ := h
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2*K/δ)),
    root4_tendsto.eventually (eventually_ge_atTop 2)] with X hxh hx
  intro N hn
  let t := (X:ℝ)^(1/16:ℝ)
  change 2*K/δ ≤ t at hxh
  have h0 : 0 ≤ t := by unfold t; positivity
  have h4 : t^4 = root4 X := by
    unfold t root4
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hq : t^2 ≤ 2 * sqrt (depth X) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,show 2 * 2 = 4 from rfl,h4,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [(depth_bounds hx).2.2,Nat.cast_nonneg (α := ℝ) (depth X)]
  have hpow : (N:ℝ)^(1/16:ℝ) ≤ t :=
    rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn.2) (by norm_num)
  have hn' : 0 < N := by have := hn.1; omega
  linarith only [hb N hn',mul_le_mul_of_nonneg_left hpow hk.le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hxh) h0,
    mul_le_mul_of_nonneg_left hq hd.le]

theorem series_lower (hm : Multipliable twinAt) (h : SeriesInput) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, Shell X N → Even N →
      singular N - δ ≤ partialSeries N (depth X) := by
  filter_upwards [small_tail h δ hd,root4_tendsto.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 4] with X hs hx hx'
  intro N hn he
  have hD := (depth_bounds hx).1
  have hu := (div_le_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hD))).mpr (hs N hn)
  have h₂ : 2 ≤ N := by have := hn.1; omega
  linarith only [singular_product h₂ he hm,series_loss hD (depth_le hx hn),hu]

theorem ap_cost_upper {X : ℕ} (hx : 1 ≤ X) {c K : ℝ} (hc : 0 < c) (hk : 0 < K) :
    apCost c K X ≤ (2+9*c+K)*sqrt X*ell X^2 := by
  have hl : 1 ≤ ell X := ell_one hx
  have h₁ : 0 ≤ log X := log_nonneg (by exact_mod_cast hx)
  have h₂ : log X ≤ ell X := by unfold ell; linarith
  have hs : 1 ≤ sqrt X := one_le_sqrt.mpr (by exact_mod_cast hx)
  have h₃ := one_le_pow₀ hl (n := 2)
  have h₄ : log X ≤ sqrt X * ell X ^ 2 :=
    h₂.trans ((by nlinarith only [hl] : ell X ≤ ell X^2).trans (le_mul_of_one_le_left
      (sq_nonneg _) hs))
  unfold apCost budget
  linarith only [h₄,one_le_mul_of_one_le_of_one_le hs h₃,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (show 0 ≤ c*sqrt X by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ K*sqrt X by positivity)]

theorem norm_upper (h : RatioInput) {X : ℕ} (hx : 2 ≤ root4 X) (hx' : 1 ≤ X) :
    rNorm (depth X) ≤ 4 * root4 X * ell X ^ 2 := by
  have hdx := depth_le hx (show Shell X X from ⟨by omega,le_rfl⟩)
  exact norm_at_depth hx fun q hq hq' => h X hx' q hq (hq'.trans hdx)

theorem cost_vanishes (hr : RatioInput) {c K ε : ℝ} (hc : 0 < c) (hk : 0 < K)
    (he : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    rNorm (depth X) * apCost c K X + 2*K*sqrt X*log X ≤ ε*X := by
  have hq := quartic_error (show 0 < 4*(2+9*c+K)+2*K by positivity) he 4
  filter_upwards [hq,root4_tendsto.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with X h hx hx'
  have hrt := root4_pos hx'
  have h₁ := mul_le_mul (norm_upper hr hx hx') (ap_cost_upper hx' hc hk)
    (apCost_nonneg hc hk hx') (by positivity)
  have h₂ : log X ≤ root4 X * ell X ^ 4 := by
    have hl : 1 ≤ ell X := ell_one hx'
    have hle : ell X ≤ ell X^4 := le_self_pow₀ hl (by decide)
    exact (show log X ≤ ell X by unfold ell; linarith).trans
      (hle.trans (le_mul_of_one_le_left (by positivity) (root4_one hx')))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*K*sqrt X by positivity)
  rw [← root4_sq] at h₁ h₃ ⊢
  linarith only [h,h₁,h₃]

end
end ExceptionalSetResearch.RoughShift

/-! 二阶矩估计的统一形式。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real Finset
noncomputable section

def excSize (X : ℕ) := sqrt X * ell X ^ 3

def MomentInput : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, U ≤ X →
    ∑ N ∈ range (X+1), discrepancy (depth X) N U ^ 2 ≤ K * excSize X * (X:ℝ)^2

end
end ExceptionalSetResearch.RoughShift

/-! 固定数量的网格前缀同时有效。网格间距与 X 成比例，网格点总数独立于 X。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real Finset
noncomputable section

def meshSize : ℕ := 1000000000000
def meshStep (X : ℕ) := X/meshSize+1
def nodes (X : ℕ) : Finset ℕ :=
  ((range (meshSize+1)).image (fun i => i*meshStep X)).filter (fun U => U ≤ X)

def aligned (X k : ℕ) := k/meshStep X * meshStep X

def Regular (X N : ℕ) (ε : ℝ) : Prop :=
  ∀ U ∈ nodes X, |discrepancy (depth X) N U| ≤ ε * X

def offGrid (X : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun N => ¬ Regular X N ε

theorem nodes_card (X : ℕ) : (nodes X).card ≤ meshSize+1 :=
  (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)

theorem aligned_bounds (X k : ℕ) :
    aligned X k ≤ k ∧ k < aligned X k + meshStep X := by
  have hs : 0 < meshStep X := Nat.succ_pos _
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  have ht := Nat.mod_lt k hs
  have he := Nat.div_add_mod k (meshStep X)
  unfold aligned
  rw [Nat.mul_comm]
  omega

theorem aligned_mem {X k : ℕ} (hk : k ≤ X) : aligned X k ∈ nodes X := by
  have ht : X < meshSize * meshStep X := by
    have h : 0 < meshSize := by decide
    rw [meshStep,mul_add,mul_one]
    have h₁ := Nat.mod_lt X h
    have h₂ := Nat.mod_add_div X meshSize
    omega
  have h : k/meshStep X < meshSize :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hk.trans_lt ht)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_lt h),rfl⟩,
    (aligned_bounds _ _).1.trans hk⟩

theorem step_small {X N : ℕ} (hn : meshSize ≤ N) (h : Shell X N) :
    (meshSize:ℝ) * meshStep X ≤ 3 * N := by
  have h₁ := Nat.div_mul_le_self X meshSize
  have h₂ := h.1
  exact_mod_cast (show meshSize * meshStep X ≤ 3*N by
    rw [meshStep,mul_add,mul_one,mul_comm meshSize (X/meshSize)]
    omega)

theorem grid_fails {X N : ℕ} {ε : ℝ} (he : 0 < ε) (h : N ∈ offGrid X ε) :
    (ε*X)^2 ≤ ∑ U ∈ nodes X, discrepancy (depth X) N U ^ 2 := by
  classical
  have hn := (mem_filter.mp h).2
  unfold Regular at hn
  push Not at hn
  obtain ⟨U,hu,h₁⟩ := hn
  apply le_trans (b := discrepancy (depth X) N U ^ 2)
  · simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h₁.le 2
  exact single_le_sum (f := fun U => discrepancy (depth X) N U ^ 2) (fun _ _ => sq_nonneg _) hu

theorem grid_bound (hm : MomentInput) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ((offGrid X ε).card:ℝ) ≤ K * excSize X := by
  classical
  obtain ⟨C,hc,h⟩ := hm
  refine ⟨((meshSize:ℝ)+1)*C/ε^2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hh hx
  have hb : offGrid X ε ⊆ range (X+1) := filter_subset _ _
  have h₁ := sum_le_sum (fun N hn => grid_fails he (X := X) (N := N) hn)
  rw [sum_const,nsmul_eq_mul,sum_comm] at h₁
  have h₂ : ∀ U ∈ nodes X, ∑ N ∈ offGrid X ε, discrepancy (depth X) N U ^ 2 ≤
      C * excSize X * (X:ℝ)^2 := fun U hu =>
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)).trans
      (hh U (mem_filter.mp hu).2)
  have h₃ := h₁.trans (sum_le_sum h₂)
  rw [sum_const,nsmul_eq_mul] at h₃
  have hn : ((nodes X).card:ℝ) ≤ (meshSize:ℝ)+1 := by exact_mod_cast nodes_card X
  have hs : 0 ≤ excSize X := mul_nonneg (sqrt_nonneg _)
    (pow_nonneg (zero_le_one.trans (ell_one hx)) _)
  apply le_of_mul_le_mul_right _ (show 0 < (ε*X)^2 by positivity)
  apply (h₃.trans (mul_le_mul_of_nonneg_right hn (by positivity))).trans_eq
  field_simp

end
end ExceptionalSetResearch.RoughShift
