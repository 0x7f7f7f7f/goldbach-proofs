import Conjectures.TriangleLogSaving.Rv01.EnergyCut

noncomputable section
namespace TriangleRv01.Energy
open Finset MeasureTheory Real
open scoped Classical

variable {c : Case} {u v t : ℝ}

def area (m : Modes c) (v : ℝ) :=
  ∫ y in Set.Icc c.Y c.H, ‖m.value (y+v)‖^2

lemma area_nonneg (m : Modes c) (v : ℝ) : 0 ≤ area m v :=
  integral_nonneg fun _ => sq_nonneg _

lemma sq_int (m : Modes c) (v u t : ℝ) :
    IntegrableOn (fun y => ‖m.value (y+v)‖^2) (Set.Icc u t) := by
  simp_rw [norm_expand]
  exact integrable_finsetSum _ (fun l _ => integrable_finsetSum _ fun k _ => pair_int m l k v u t)

lemma sq_interval (m : Modes c) (hu : u ≤ t) :
    IntervalIntegrable (fun y => ‖m.value y‖^2) volume u t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu]
  simpa only [add_zero] using sq_int m 0 u t

lemma expand_area (m : Modes c) (v : ℝ) :
    area m v = ∑ l ∈ m.s, ∑ k ∈ m.s, ∫ y in Set.Icc c.Y c.H, pair m l k v y := by
  unfold area
  simp_rw [norm_expand]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun k _ => pair_int m l k v c.Y c.H)]
  exact sum_congr rfl fun l _ => integral_finsetSum _ (fun k _ => pair_int m l k v c.Y c.H)

lemma expand_energy (m : Modes c) (v : ℝ) :
    m.energy c.Y v =
      ∑ l ∈ m.s, ∑ k ∈ m.s, ∑ n ∈ c.band c.Y c.H, pair m l k v (log n) / (n:ℝ) := by
  unfold Modes.energy
  simp_rw [norm_expand,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_comm

namespace Ready
variable (h : Ready c) (m : Modes c)
include h

lemma error_sum :
    (m.s.card:ℝ)*((m.s.card:ℝ)*(exp (15*c.Z)*exp (-(60*c.Z)))) ≤ 1 := by
  have hs := h.card m
  apply (mul_le_mul hs (mul_le_mul_of_nonneg_right hs (by positivity))
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  linarith [h.zn]

lemma price (hv : v ∈ Set.Icc 0 c.Z) :
    |m.energy c.Y v-c.density*area m v| ≤ 1 := by
  rw [expand_energy,expand_area,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have he (l) (hl : l ∈ m.s) :
      |(∑ k ∈ m.s, ∑ n ∈ c.band c.Y c.H, pair m l k v (log n) / (n:ℝ)) -
      c.density*(∑ k ∈ m.s, ∫ y in Set.Icc c.Y c.H, pair m l k v y)| ≤
      (m.s.card:ℝ)*(exp (15*c.Z)*exp (-(60*c.Z))) := by
    rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun k hk => h.pair_price m hl hk hv)).trans
    rw [sum_const,nsmul_eq_mul]
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  exact h.error_sum m

lemma area_eq : area m 0 = ∫ y in c.Y..c.H, ‖m.value y‖^2 := by
  simp only [area,add_zero,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [h.Y_room] : c.Y ≤ c.H)]

lemma area_shift (hv : v ∈ Set.Icc 0 c.Z) : area m v ≤ area m 0 := by
  have he : c.Y ≤ c.H := by linarith [h.Y_room]
  have ht : c.H ≤ c.H+v := by linarith [hv.1]
  have hy : c.Y+v ≤ c.H := h.hot hv
  have hz : (∫ y in c.H..c.H+v, ‖m.value y‖^2) = 0 := by
    have hu : (∫ y in c.H..c.H+v, ‖m.value y‖^2) =
        ∫ _ in c.H..c.H+v, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro y hy
      simp [value_out m hy.1]
    rw [hu,intervalIntegral.integral_zero]
  rw [h.area_eq,area,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he,
    intervalIntegral.integral_comp_add_right (fun y => ‖m.value y‖^2) v,
    ← intervalIntegral.integral_add_adjacent_intervals (sq_interval m hy) (sq_interval m ht),
    hz,add_zero]
  exact intervalIntegral.integral_mono_interval (by linarith [hv.1]) hy le_rfl
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (sq_interval m he)

lemma area_bound : c.density * area m 0 ≤ 1 + m.energy c.Y 0 := by
  have ht := (abs_le.mp (h.price m ⟨le_rfl,h.zn.le⟩)).1
  linarith

lemma center (hv : v ∈ Set.Icc 0 c.Z) : m.energy c.Y v ≤ 2 + m.energy c.Y 0 := by
  have ht := (abs_le.mp (h.price m hv)).2
  have hh := (mul_le_mul_of_nonneg_left (h.area_shift m hv) h.rho.le).trans (h.area_bound m)
  linarith

end Ready
end TriangleRv01.Energy
end
