import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Labels
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Variance

/-! 对每张表在不相交的 k 段中各取一个点，比较输入数与可区分的计数向量数。 -/

open Finset Real Filter
namespace DM02

variable {D k m : ℕ}

def locate (m : ℕ) (i : Fin k) (t : Fin m) : ℕ := m*i.val+t.val

def sample (f : Fin k → Fin m) : Finset ℕ := univ.image fun i => locate m i (f i)

theorem locate_inj {i j : Fin k} {u v : Fin m} (h : locate m i u = locate m j v) :
    i = j ∧ u = v := by
  have hp : 0 < m := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have he := congrArg (fun n => n/m) h
  have hf := congrArg (fun n => n % m) h
  simp only [locate, Nat.mul_add_div hp, Nat.div_eq_of_lt u.isLt, Nat.div_eq_of_lt v.isLt, add_zero] at he
  simp only [locate, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at hf
  exact ⟨Fin.ext he, Fin.ext hf⟩

theorem sample_inj : Function.Injective (sample (k := k) (m := m)) := by
  intro f g h
  funext i
  have hi : locate m i (f i) ∈ sample g := by
    rw [← h]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,he⟩ := mem_image.mp hi
  obtain ⟨rfl,hh⟩ := locate_inj he
  exact hh.symm

theorem sample_size (f : Fin k → Fin m) : (sample f).card = k := by
  rw [sample,card_image_of_injective _ (fun _ _ h => (locate_inj h).1),card_univ,Fintype.card_fin]

theorem sample_interval (f : Fin k → Fin m) : sample f ⊆ Icc 0 (m*k) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  apply mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have hle := Nat.mul_le_mul_left m i.isLt
  rw [Nat.mul_succ] at hle
  exact le_trans (Nat.add_le_add_left (f i).isLt.le _) hle

def entry (i : Fin k) (t : Fin m) (j : Label D) : ℕ := if hit (locate m i t) j then 1 else 0

theorem entry_sq (i : Fin k) (t : Fin m) (D : ℕ) :
    (∑ j : Label D, (entry i t j : ℝ)^2) ≤ D := by
  have he (j : Label D) : (entry i t j : ℝ)^2 =
      if hit (locate m i t) j then 1 else 0 := by unfold entry; split <;> norm_num
  simp only [he, sum_boole]
  exact_mod_cast hit_bound D (locate m i t)

theorem entry_total (f : Fin k → Fin m) (j : Label D) :
    (∑ i, entry i (f i) j) = (fibre (sample f) j.val.1 j.val.2).card := by
  have hs (S : Finset ℕ) : (fibre S j.val.1 j.val.2).card =
      ∑ x ∈ S, if hit x j then 1 else 0 := by simp [hit, fibre]
  rw [hs,sample,sum_image]
  · rfl
  · exact fun _ _ _ _ h => (locate_inj h).1

/-- 可直接代入任意有限参数，判据同时保证非空、不交和每个余类匹配。 -/
theorem finite_upper (hd : 1 ≤ D) (hm : 0 < m)
    (hsize : exp k * (12*√(D:ℝ))^rankCount D < (m : ℝ)^k) :
    ∃ A B, Pair D (m*k) A B ∧ A.card = B.card ∧ A.card ≤ k := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h : exp (Fintype.card (Fin k)) * (12*√(D:ℝ))^Fintype.card (Label D) <
      (Fintype.card (Fin m) : ℝ)^Fintype.card (Fin k) := by
    simpa only [Fintype.card_fin, label_size] using hsize
  obtain ⟨f,g,hfg,he⟩ := exists_collision (entry (k:=k) (m:=m) (D:=D)) (D := D) (by exact_mod_cast hd)
    (fun i t => entry_sq i t D) h
  have hs : Same D (sample f) (sample g) := by
    apply same_iff_labels.mpr
    intro j
    rw [← entry_total, ← entry_total]
    exact he j
  have hp := cancel_common hd (sample_interval f) (sample_interval g) (sample_inj.ne hfg) hs
  refine ⟨_,_,hp,hp.2.2.2.2.2.card hd,?_⟩
  exact le_trans (card_le_card sdiff_subset) (sample_size f).le

theorem size_by_logs (hd : 1 ≤ D) (hm : 0 < m)
    (h : (k:ℝ) + rankCount D * (log 12 + log D / 2) < (k:ℝ)*log m) :
    exp k * (12*√(D:ℝ))^rankCount D < (m : ℝ)^k := by
  have hp : 0 < (D:ℝ) := by positivity
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne'
    (by positivity), log_exp, log_pow, log_mul (by norm_num) (by positivity),
    log_sqrt hp.le, log_pow]
  exact h

/-- 在三次跨度下，表长可做到分圆总次数的一半加任意固定比例。 -/
theorem upper_asymptotic {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ D : ℕ in atTop, ∃ A B, Pair D (D^3) A B ∧ A.card = B.card ∧
      (A.card : ℝ) ≤ β * rankCount D := by
  let c := (1/2 + min β 1)/2
  have hl : 1/2 < c := by unfold c; linarith [lt_min hb (by norm_num : (1:ℝ)/2 < 1)]
  have hu : c < 1 := by unfold c; linarith [min_le_right β 1]
  have hc : c < β := by unfold c; linarith [min_le_left β 1]
  have hs : Tendsto (fun D : ℕ => log (D:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun D : ℕ => (rankCount D : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => ?_)
    filter_upwards [eventually_ge_atTop n] with D hD
    have hv : ∑ d ∈ Icc 1 D, 1 ≤ rankCount D :=
      sum_le_sum fun d hd => Nat.totient_pos.mpr (mem_Icc.mp hd).1
    simpa using hD.trans (show D ≤ rankCount D by simpa using hv)
  filter_upwards [eventually_ge_atTop 1,
    hs.eventually (eventually_gt_atTop ((1 + log 12)/(c-1/2))),
    hr.eventually (eventually_gt_atTop (1/(β-c)))] with D hd hlog hrank
  let r := rankCount D
  have hpos : 0 < r := rankCount_pos hd
  have hpr : 0 < (r:ℝ) := by positivity
  let k := ⌈c * (r:ℝ)⌉₊
  have hk : c * (r:ℝ) ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < c*r + 1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith) hpr.le)
  have hk1 : k ≤ r := Nat.ceil_le.mpr (by nlinarith)
  have hk2 : (k:ℝ) ≤ r := by exact_mod_cast hk1
  have hlog' : 1 + log 12 < log D * (c-1/2) := (div_lt_iff₀ (by linarith)).mp hlog
  have hr' : 1 < (r:ℝ) * (β-c) := (div_lt_iff₀ (by linarith)).mp hrank
  have hsize : (k:ℝ) + r * (log 12 + log D / 2) < (k:ℝ)*log D := by
    have hn := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hd)
    nlinarith [mul_lt_mul_of_pos_right hlog' hpr, mul_le_mul_of_nonneg_right hk hn]
  obtain ⟨A,B,⟨ha,hb',hpair⟩,he,hkA⟩ := finite_upper hd hd (size_by_logs hd hd hsize)
  have hN : D*k ≤ D^3 := by
    simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left D (hk1.trans (rankCount_le D))
  have hsub := Icc_subset_Icc (le_refl 0) hN
  refine ⟨A,B,⟨ha.trans hsub,hb'.trans hsub,hpair⟩,he,?_⟩
  change (A.card:ℝ) ≤ β*r
  exact (Nat.cast_le.mpr hkA).trans (by nlinarith)

end DM02
