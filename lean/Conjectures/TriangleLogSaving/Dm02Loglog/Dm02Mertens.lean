import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02CoprimeSum
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

/-! 用受信的梅滕斯乘积定理估计公差保留的互素比例。 -/

open Finset Real Filter Topology
namespace DM02
noncomputable section

def eulerFactor := exp (-eulerMascheroniConstant)

def cut (η : ℝ) (D : ℕ) := ⌊η * log D⌋₊

def wheelStep (Y : ℕ) := Y.lcmUpto^2

variable {η : ℝ} {D Y n : ℕ}

theorem eulerFactor_pos : 0 < eulerFactor := exp_pos _

theorem wheel_pos (Y : ℕ) : 0 < wheelStep Y := pow_pos (Nat.lcmUpto_pos Y) _

theorem wheel_factors (Y : ℕ) : (wheelStep Y).primeFactors = Y.primesLE := by
  rw [wheelStep,Nat.primeFactors_pow _ (by decide)]
  have hf : Y.lcmUpto ∣ Y.factorial := Finset.lcm_dvd fun d hd =>
    Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp (h.2.1.trans hf),h.1⟩,
    fun h => ⟨h.2,Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨h.2.pos,h.1⟩),Nat.lcmUpto_ne_zero _⟩⟩

theorem wheel_density (Y : ℕ) : proportion (wheelStep Y) = density Y.primesLE := by
  rw [← density_factors (wheel_pos _),wheel_factors]

theorem mertens_wheel :
    Tendsto (fun y : ℕ => log ((y:ℝ)+1) * proportion (wheelStep y)) atTop (𝓝 eulerFactor) := by
  have ht : Tendsto (fun y : ℕ => (y:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  apply (ChenMertens.mertens_third_asymptotic.comp ht).congr'
  filter_upwards with y
  have he : ⌈(y:ℝ)+1⌉₊ = y+1 := by rw [← Nat.cast_succ,Nat.ceil_natCast]
  have hp : (range (y+1)).filter Nat.Prime = y.primesLE := by
    ext p
    simp [Nat.mem_primesLE]
  simp only [Function.comp_apply,he,hp,wheel_density,density,one_div]

theorem logD_top : Tendsto (fun D : ℕ => log D) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglogD_top : Tendsto (fun D : ℕ => log (log D)) atTop atTop :=
  tendsto_log_atTop.comp logD_top

theorem cut_top (he : 0 < η) : Tendsto (cut η) atTop atTop :=
  tendsto_nat_floor_atTop.comp (logD_top.const_mul_atTop he)

theorem cut_le (he : 0 < η) (D : ℕ) : (cut η D : ℝ) ≤ η * log D :=
  Nat.floor_le (mul_nonneg he.le (log_natCast_nonneg _))

theorem cut_density (he : 0 < η) (hu : η ≤ 1/2) :
    Tendsto (fun D : ℕ => log (log D)*proportion (wheelStep (cut η D))) atTop
      (𝓝 eulerFactor) := by
  have ht := cut_top he
  have ha : Tendsto (fun D => log ((cut η D:ℝ)+1)) atTop atTop := by
    apply tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun D => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp ht)
  have hm := mertens_wheel.comp ht
  have hz : Tendsto (fun D => proportion (wheelStep (cut η D))) atTop (𝓝 0) := by
    apply (hm.div_atTop ha).congr'
    filter_upwards [ha.eventually_gt_atTop 0] with D hd
    exact mul_div_cancel_left₀ _ hd.ne'
  have hb := hm.sub (hz.const_mul (log η))
  rw [mul_zero,sub_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hb
  · filter_upwards [logD_top.eventually_ge_atTop 2] with D hd
    have h : (cut η D:ℝ)+1 ≤ log D := by nlinarith [cut_le he D]
    exact mul_le_mul_of_nonneg_right (log_le_log (by positivity) h)
      (show 0 ≤ proportion _ by unfold proportion; positivity)
  · filter_upwards [logD_top.eventually_ge_atTop 2] with D hd
    have h : η*log D ≤ (cut η D:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hl := log_le_log (by positivity) h
    rw [log_mul he.ne' (by linarith)] at hl
    simp only [Function.comp_apply]
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ proportion (wheelStep (cut η D))
      by unfold proportion; positivity)]

theorem cut_step (he : 0 < η) :
    ∀ᶠ D : ℕ in atTop, log (wheelStep (cut η D)) ≤ 4*η*log D := by
  have hh := Nat.tendsto_log_lcmUpto_div_atTop.eventually_lt_const
    (by norm_num : (1:ℝ) < 2)
  filter_upwards [(cut_top he).eventually hh,(cut_top he).eventually_gt_atTop 0]
    with D h hd
  have hl : log (cut η D).lcmUpto < 2*(cut η D:ℝ) := (div_lt_iff₀ (by positivity)).mp h
  rw [wheelStep,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  linarith [cut_le he D]

theorem cut_step_le (he : 0 < η) (hu : η ≤ 1/4) :
    ∀ᶠ D : ℕ in atTop, wheelStep (cut η D) ≤ D := by
  filter_upwards [cut_step he,eventually_ge_atTop 1] with D h hd
  have hr : (wheelStep (cut η D):ℝ) ≤ D := by
    apply (log_le_log_iff (by exact_mod_cast wheel_pos _) (by positivity)).mp
    exact h.trans (mul_le_of_le_one_left (log_natCast_nonneg _) (by linarith))
  exact_mod_cast hr

end
end DM02
