import Conjectures.TriangleLogSaving.Rv01.EnergyProbe

noncomputable section
namespace TriangleRv01.Energy
open Finset MeasureTheory Real
open scoped Classical RealInnerProductSpace
variable {c : Case} {x y u v : ℝ} {l k : ℕ}
namespace Ready
variable (h : Ready c) (m : Modes c)
include h

lemma stop_mem (hl : l ∈ m.s) (hk : k ∈ m.s) (hv : v ∈ Set.Icc 0 c.Z) :
    stop c l k v ∈ Set.Icc c.Y c.H := by
  constructor
  · exact le_min (by linarith [h.yh,h.zy,m.short l hl,hv.2,h.zn])
      (by linarith [h.yh,h.zy,m.short k hk,hv.2,h.zn])
  exact (min_le_left _ _).trans (by linarith [log_natCast_nonneg l,hv.1])

lemma arg (hv : v ∈ Set.Icc 0 c.Z) (hy : y ∈ Set.Icc c.Y (stop c l k v)) :
    |y+v| ≤ c.H := by
  have he := hy.2.trans (min_le_left _ _)
  rw [abs_of_nonneg (by linarith [hy.1,hv.1,h.Y_pos] : 0 ≤ y+v)]
  linarith [log_natCast_nonneg l]

lemma double_size : 2*(exp (6*c.Z)*exp (6*c.Z)) ≤ exp (15*c.Z) := by
  apply (mul_le_mul_of_nonneg_right (h.expZ (by norm_num : (2:ℝ) ≤ 1000000))
    (by positivity : 0 ≤ exp (6*c.Z)*exp (6*c.Z))).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [h.zn]

lemma cross_size (hl : l ∈ m.s) (hk : k ∈ m.s) (hv : v ∈ Set.Icc 0 c.Z)
    (hy : y ∈ Set.Icc c.Y (stop c l k v)) : |cross m l k v y| ≤ exp (15*c.Z) := by
  have hh := h.arg hv hy
  apply (abs_real_inner_le_norm ..).trans
  apply (mul_le_mul (h.line_size m hl hh) (h.line_size m hk hh)
    (norm_nonneg _) (exp_pos _).le).trans
  linarith [h.double_size,mul_pos (exp_pos (6*c.Z)) (exp_pos (6*c.Z))]

lemma cross_lip (hl : l ∈ m.s) (hk : k ∈ m.s) (hv : v ∈ Set.Icc 0 c.Z)
    (hx : x ∈ Set.Icc c.Y (stop c l k v)) (hy : y ∈ Set.Icc c.Y (stop c l k v)) :
    |cross m l k v x - cross m l k v y| ≤ exp (15*c.Z) * |x-y| := by
  have hp := h.arg hv hx
  have hq := h.arg hv hy
  have h₁ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h.line_diff m hl hp hq) (h.line_size m hk hp) (norm_nonneg _) (by positivity))
  have h₂ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h.line_size m hl hq) (h.line_diff m hk hp hq) (norm_nonneg _) (by positivity))
  rw [inner_sub_left,add_sub_add_right_eq_sub] at h₁
  rw [inner_sub_right,add_sub_add_right_eq_sub] at h₂
  apply (abs_sub_le ..).trans
  apply (add_le_add h₁ h₂).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h.double_size (abs_nonneg _))
  exact le_of_eq (by ring)

lemma cross_price (hl : l ∈ m.s) (hk : k ∈ m.s) (hv : v ∈ Set.Icc 0 c.Z) :
    |(∑ n ∈ c.band c.Y (stop c l k v), cross m l k v (log n)/(n:ℝ)) -
       c.density * ∫ y in Set.Icc c.Y (stop c l k v), cross m l k v y| ≤
      exp (15*c.Z)*exp (-(60*c.Z)) := by
  have ht := h.stop_mem m hl hk hv
  have hh := h.sv.approx c.Y (stop c l k v) le_rfl ht.1 ht.2
    (fun y => (cross m l k v y:ℂ)) (exp (15*c.Z)) (exp_pos _).le
    (fun _ hy => by rw [Complex.norm_real,Real.norm_eq_abs];exact h.cross_size m hl hk hv hy)
    (fun _ hx _ hy => by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact h.cross_lip m hl hk hv hx hy)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,← integral_complex_ofReal]
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using hh

lemma pair_price (hl : l ∈ m.s) (hk : k ∈ m.s) (hv : v ∈ Set.Icc 0 c.Z) :
    |(∑ n ∈ c.band c.Y c.H, pair m l k v (log n)/(n:ℝ)) -
       c.density * ∫ y in Set.Icc c.Y c.H, pair m l k v y| ≤
      exp (15*c.Z)*exp (-(60*c.Z)) := by
  have ht := (h.stop_mem m hl hk hv).2
  have he : Set.Icc c.Y c.H ∩ Set.Iic (stop c l k v) = Set.Icc c.Y (stop c l k v) := by
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht⟩,h.2⟩⟩
  have hf : c.band c.Y (stop c l k v) =
      (c.band c.Y c.H).filter (fun n : ℕ => log n ≤ stop c l k v) := by
    ext n
    simp only [Case.band,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans ht⟩,h.2.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩⟩
  rw [pair_cut,setIntegral_indicator measurableSet_Iic,he]
  have hh := h.cross_price m hl hk hv
  rw [hf,sum_filter] at hh
  simp only [Set.indicator,Set.mem_Iic,ite_div,zero_div]
  exact hh

end Ready

lemma pair_int (m : Modes c) (l k : ℕ) (v r t : ℝ) :
    IntegrableOn (pair m l k v) (Set.Icc r t) := by
  rw [pair_cut]
  exact ((cross_ct m l k v).integrableOn_Icc).indicator measurableSet_Iic

end TriangleRv01.Energy
end
