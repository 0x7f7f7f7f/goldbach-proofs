import Conjectures.TriangleLogSaving.Zd04.Samples.Period

/- Subtract the constant period before sampling the theta series. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace HalfLog

theorem flat_form (k : ℕ) : flat (form k) :=
  cusp_flat (form_diff k) (form_cusp k)

theorem flat_centered (k : ℕ) : flat (centered k) := by
  let c := arcInt (form k) / 2
  constructor
  · intro z hz
    exact (form_diff k z hz).sub ((form_diff 0 z hz).const_mul c)
  intro m
  obtain ⟨A, ha, hA⟩ := (flat_form k).2 m
  obtain ⟨B, hb, hB⟩ := (flat_form 0).2 m
  refine ⟨A+‖c‖*B, by positivity, fun t ht => ?_⟩
  refine (norm_sub_le (form k (arc t)) (c * form 0 (arc t))).trans ?_
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add (hA t ht) (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _))

private theorem weight_int {g : ℂ → ℂ} (hg : flat g) :
    IntegrableOn (weight g) (Ioo (-1:ℝ) 1) := by
  obtain ⟨C, _, hC⟩ := hg.2 0
  have hc : ContinuousOn (weight g) (Ioo (-1:ℝ) 1) := by
    intro t ht
    exact (speed_cont.continuousAt.mul ((hg.1 (arc t) (arc_pos ht)).continuousAt.comp
      (f := arc) (x := t) arc_cont.continuousAt)).continuousWithinAt
  refine (integrableOn_const (C := 2*C) measure_Ioo_lt_top.ne).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [weight, norm_mul]
  exact mul_le_mul (speed_bound t) (by simpa using hC t ht) (norm_nonneg _) (by norm_num)

private theorem arcInt_linear {g h : ℂ → ℂ} (hg : flat g) (hh : flat h) (c : ℂ) :
    arcInt (fun z => g z - c*h z) = arcInt g - c*arcInt h := by
  have he : weight (fun z => g z - c*h z) = fun t => weight g t - c*weight h t := by
    funext t
    unfold weight
    ring
  unfold arcInt
  rw [he, integral_sub (weight_int hg) ((weight_int hh).const_mul c), integral_const_mul]

theorem arcInt_centered (k : ℕ) : arcInt (centered k) = 0 := by
  unfold centered
  rw [arcInt_linear (flat_form k) (flat_form 0), Samples.arcInt_form_zero]
  ring

theorem centered_period {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    arcInt (twisted n (centered k)) = if k=n then 4 else 0 := by
  have hn' := hk.trans hn
  let c := arcInt (form k)/2
  have he : twisted n (centered k) =
      fun z => twisted n (form k) z - c*twisted n (form 0) z := by
    funext z
    unfold twisted centered c
    ring
  have hf (j : ℕ) : flat (twisted n (form j)) :=
    cusp_flat (Samples.twisted_diff hn' j) (Samples.twisted_cusp hn' j)
  rw [he, arcInt_linear (hf k) (hf 0), Samples.arcInt_twisted n k hn' hn,
    Samples.arcInt_twisted n 0 hn' (Nat.zero_le n), ite_eq_right (by omega : 0 ≠ n)]
  split_ifs <;> ring

theorem packet_node {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    packet (centered k) (node n) = if k=n then Real.exp (node n/2)*4 else 0 := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : Real.exp (2*node n) = (n:ℝ) := by
    rw [node, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log hpos]
  have he : (fun t => weight (centered k) t * wave (arc t) (node n)) =
      weight (twisted n (centered k)) := by
    funext t
    simp only [weight, wave, hx, Complex.ofReal_natCast, twisted, mul_assoc]
  rw [packet, he, ← arcInt, centered_period hk hn]
  split_ifs <;> norm_num

end HalfLog
