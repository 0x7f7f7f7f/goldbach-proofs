import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02PoolVariance
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02WheelCost

/-! 当每张表的容量略大于计数维数的一半，取整与公差的损失都可以吸收。 -/

open Finset Real Filter
namespace DM02
noncomputable section

variable {D M m k r Y : ℕ} {δ : ℝ}

theorem cost_bounds (hd : 1 ≤ D) (hy : 0 < Y) : 1 ≤ poolCost D Y ∧ poolCost D Y ≤ D^2 := by
  have hs : wheelPool D Y ⊆ Icc 1 D := pool_subset _ _ _
  have he := wheel_reduce hy (show 1 ∈ Icc 1 D from mem_Icc.mpr ⟨le_rfl,hd⟩)
  refine ⟨le_trans (mem_Icc.mp (hs he)).1 (single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) he),?_⟩
  calc
    _ ≤ ∑ _ ∈ wheelPool D Y, D := sum_le_sum fun _ h => (mem_Icc.mp (hs h)).2
    _ ≤ ∑ _ ∈ Icc 1 D, D := sum_le_sum_of_subset hs
    _ = D^2 := by simp [pow_two]

theorem quotient_log (hm : 0 < M) (hle : M ≤ D) :
    log D ≤ log (D/M:ℕ) + log 2 + log M := by
  have h : 1 ≤ D/M := Nat.div_pos hle hm
  have hn : D ≤ D/M*2*M := (Nat.lt_mul_div_succ D hm).le.trans
    (by rw [mul_comm M]; exact Nat.mul_le_mul_right M (by omega))
  have hd := hm.trans_le hle
  have he := log_le_log (show 0 < (D:ℝ) by positivity)
    (show (D:ℝ) ≤ ↑(D/M:ℕ)*2*M by exact_mod_cast hn)
  rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by norm_num)] at he

theorem scale_room (hr : 0 < r) (hk : k ≤ r) (hb : (1/2+δ)*r ≤ k)
    (hm : 0 < M) (hle : M ≤ D) (hc : log M ≤ 4*(δ/8)*log D)
    (hl : 1+log 12+log 2 < (δ/2)*log D) :
    (k:ℝ) + r*(log 12 + log D/2) < (k:ℝ)*log (D/M:ℕ) := by
  have hp : 0 < (r:ℝ) := by positivity
  have ht : (k:ℝ) ≤ r := by exact_mod_cast hk
  have h1 := mul_lt_mul_of_pos_right hl hp
  have h2 := mul_le_mul_of_nonneg_right hb (log_natCast_nonneg D)
  have h3 := mul_le_mul_of_nonneg_left (quotient_log hm hle) (Nat.cast_nonneg (α:=ℝ) k)
  have h4 := mul_le_mul_of_nonneg_right ht (log_natCast_nonneg M)
  have h5 := mul_le_mul_of_nonneg_right ht (show 0 ≤ log 2 by linarith [log_two_gt_d9])
  linarith [mul_le_mul_of_nonneg_left hc hp.le]

theorem scale_capacity (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    ∀ᶠ D : ℕ in atTop, ∃ A B, Pair D (D^3) A B ∧ A.card = B.card ∧
      (A.card:ℝ) ≤ (1/2+δ)*poolCost D (cut (δ/8) D)+1 := by
  have he : 0 < δ/8 := by positivity
  have hh := logD_top.eventually_gt_atTop ((1+log 12+log 2)/(δ/2))
  filter_upwards [cut_step_le he (by linarith),cut_step he,(cut_top he).eventually_gt_atTop 0,
    hh,eventually_ge_atTop 1] with D hle hc hy hl hd
  let Y := cut (δ/8) D
  let M := wheelStep Y
  let r := poolCost D Y
  let m := D/M
  let k := ⌈(1/2+δ)*r⌉₊
  have hm : 0 < M := wheel_pos _
  have hr : 1 ≤ r ∧ r ≤ D^2 := cost_bounds hd hy
  have hb : (1/2+δ)*r ≤ k := Nat.le_ceil _
  have hk : k ≤ r := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
  have hk' : (k:ℝ) < (1/2+δ)*r+1 := Nat.ceil_lt_add_one (by positivity)
  have hlog := scale_room hr.1 hk hb hm hle hc (by
    rw [mul_comm (δ/2)]
    exact (div_lt_iff₀ (by positivity)).mp hl)
  have hn : M*(m*k) ≤ D^3 := by
    rw [← mul_assoc,mul_comm M m,show D^3 = D*D^2 by ring]
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (hk.trans hr.2)
  obtain ⟨A,B,hp,he,hkA⟩ := weighted_pool_collision (S:=wheelPool D Y) hd hm
    (Nat.div_pos hle hm) (fun _ h => wheel_reduce hy h) (pool_subset _ _ _) hlog hn
  exact ⟨A,B,hp,he,(Nat.cast_le.mpr hkA).trans hk'.le⟩

end
end DM02
