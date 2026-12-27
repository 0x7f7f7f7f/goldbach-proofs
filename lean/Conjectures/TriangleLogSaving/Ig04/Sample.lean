import Conjectures.TriangleLogSaving.Ig04.SampleArithmetic

/-! Put the parity sign on the entire price, including all powers. The
power correction is supported on layers with ledge at most log N / 2. -/
noncomputable section
namespace Ig04Core
open Shape Weave Finset
open scoped Classical

namespace Sample

def grain (Y : ℝ) := 2 * Y * (Real.exp (0.27 * Y) + allowance Y)
def budget := 2 * (1+(charge+tax)) * 20^3

variable {N K j : ℕ} {s : Finset ℕ} {E : ℕ → Finset ℕ} {R : ℕ → Bool}

lemma grain_nn {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ grain Y := by
  have ht := allowance_nn hY
  unfold grain; positivity

lemma layer_empty (he : s ⊆ yard K j) (hl : Real.log N < ledge K j) : rich s N = 0 := by
  have hx : s.filter (· ≤ N) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hp,hpN⟩ := mem_filter.mp hp
    exact hl.not_ge ((zone_log (in_yard.mp (he hp)).1).1.trans (IntegerGenerator.log_mono_nat hpN))
  rw [rich,hx,sum_empty]

lemma row_error (hK : Strong K) (hj : 1 ≤ j) (he : s ⊆ yard K j)
    (hs : ∀ t, ‖(∑ p ∈ s, atom (Real.log p) t) - layer K j t‖ ≤
      Real.exp (0.26 * ledge K j) * growth t) (N : ℕ) :
    |rich s N - rowTerm K j N| ≤ grain (Real.log N) := by
  rcases le_or_gt (ledge K j) (Real.log N) with hl|hl
  · have hp := powers_gap hK hj he hs N
    have hq := layer_log_error hK hj hl hs
    exact (abs_sub_le (rich s N) (logMass s (Real.log N)) (rowTerm K j N)).trans
      ((add_le_add hp hq).trans (le_of_eq (by unfold grain; ring)))
  · rw [layer_empty he hl,layer_above hK hj hl,sub_zero,abs_zero]
    exact grain_nn (Real.log_natCast_nonneg _)

lemma rows_error (hK : Strong K) (hE : ∀ j ∈ Icc 1 N, E j ⊆ yard K j)
    (hs : ∀ j ∈ Icc 1 N, ∀ t, ‖(∑ p ∈ E j, atom (Real.log p) t) - layer K j t‖ ≤
      Real.exp (0.26 * ledge K j) * growth t) (b : Bool) :
    |rows E N b - model K N b| ≤ Real.log N * grain (Real.log N) := by
  let t := (Icc 1 N).filter (fun j => ledge K j ≤ Real.log N)
  have hY := Real.log_natCast_nonneg N
  have ht : (t.card:ℝ) ≤ Real.log N := by
    have hi : t ⊆ Icc 1 ⌊Real.log N⌋₊ := by
      intro j h
      obtain ⟨hj,hl⟩ := mem_filter.mp h
      have hj1 := (mem_Icc.mp hj).1
      have hb : (j:ℝ) ≤ ledge K j := by
        have hu := hK.narrow j
        have h0 : 0 ≤ ledge K j := by linarith only [hK.long hj1]
        exact hu.trans (mul_le_of_le_one_left h0 (by norm_num [dust]))
      exact mem_Icc.mpr ⟨hj1,Nat.le_floor (hb.trans hl)⟩
    exact (Nat.cast_le.mpr (card_le_card hi)).trans (by
      rw [Nat.card_Icc,Nat.add_sub_cancel]; exact Nat.floor_le hY)
  let e := fun j => rowSign b j * (rich (E j) N - rowTerm K j N)
  have he : rows E N b - model K N b = ∑ j ∈ t, e j := by
    rw [rows,model,←sum_sub_distrib]
    have heq : ∑ j ∈ Icc 1 N, e j = ∑ j ∈ t, e j := by
      symm
      refine sum_subset (filter_subset _ _) fun j hj hne => ?_
      have hl : Real.log N < ledge K j :=
        lt_of_not_ge fun h => hne (mem_filter.mpr ⟨hj,h⟩)
      unfold e
      rw [layer_empty (hE j hj) hl,layer_above hK (mem_Icc.mp hj).1 hl,sub_zero,mul_zero]
    rw [← heq]
    exact sum_congr rfl fun j _ => by simp only [e,rowSign,mul_sub]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ t, grain (Real.log N) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := (mem_filter.mp hj).1
      have hsign : |rowSign b j| = 1 := by cases b <;> simp [rowSign,abs_pow]
      unfold e; rw [abs_mul,hsign,one_mul]
      exact row_error hK (mem_Icc.mp hj').1 (hE j hj') (hs j hj') N
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (grain_nn hY)

lemma small_poly (Y : ℝ) : 3+Y ≤ 20 * Real.exp (0.05*Y) := by
  linarith only [Real.add_one_le_exp (0.05*Y)]

lemma rows_budget {Y : ℝ} (hY : 0 ≤ Y) :
    Y * grain Y ≤ budget * Real.exp (0.45*Y) := by
  have ht := tax_pos
  have hc := charge_nn
  have h1 : 1+(charge+tax)*(3+Y) ≤ (1+(charge+tax))*(3+Y) := by linarith only [hY]
  have h2 : Y^2 ≤ (3+Y)^2 := pow_le_pow_left₀ hY (by linarith) _
  calc
    _ = 2 * (Y^2 * (1+(charge+tax)*(3+Y))) * Real.exp (0.27*Y) := by
      unfold grain allowance; ring
    _ ≤ 2 * ((3+Y)^2 * ((1+(charge+tax))*(3+Y))) * Real.exp (0.27*Y) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul h2 h1 (by positivity) (by positivity)) (by norm_num)) (by positivity)
    _ = 2 * (1+(charge+tax)) * (3+Y)^3 * Real.exp (0.27*Y) := by ring
    _ ≤ 2 * (1+(charge+tax)) * (20 * Real.exp (0.05*Y))^3 * Real.exp (0.27*Y) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (small_poly Y) _) (by positivity)) (by positivity)
    _ = budget * Real.exp (↑(3:ℕ) * (0.05*Y)+0.27*Y) := by
      rw [budget,Real.exp_add,Real.exp_nat_mul]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
      · norm_num; linarith only [hY]
      · unfold budget; positivity

lemma combined {B : ℝ} (hB : 1 ≤ B) (hK : Strong K) (hN : 1 ≤ N)
    (hE : ∀ j ∈ Icc 1 N, E j ⊆ yard K j)
    (hs : ∀ j ∈ Icc 1 N, ∀ t, ‖(∑ p ∈ E j, atom (Real.log p) t) - layer K j t‖ ≤
      Real.exp (0.26 * ledge K j) * growth t)
    (hc : ∑ n ∈ Icc 2 N, light n * |(if R n then (1:ℝ) else 0)-multiplicity E N n| ≤ B)
    (b : Bool) :
    |book R N b - model K N b| ≤ (20*B+budget) * (N:ℝ)^(0.45:ℝ) := by
  have hY := Real.log_natCast_nonneg N
  have h0 : (0:ℝ) < N := by exact_mod_cast hN
  have hb : 0 ≤ B := zero_le_one.trans hB
  have h1 : Real.exp (0.40*Real.log N) * Real.log N * B ≤ 20*B * Real.exp (0.45*Real.log N) := by
    have ht : Real.log N ≤ 20 * Real.exp (0.05*Real.log N) := by
      linarith only [small_poly (Real.log N)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (Real.exp_pos (0.40*Real.log N)).le) hb).trans ?_
    rw [show (0.45:ℝ)*Real.log N = 0.40*Real.log N + 0.05*Real.log N by ring,Real.exp_add]
    exact le_of_eq (by ring)
  rw [Real.rpow_def_of_pos h0,mul_comm (Real.log N),add_mul]
  exact (abs_sub_le (book R N b) (rows E N b) (model K N b)).trans
    (add_le_add ((nudge_total b hE hc).trans h1)
      ((rows_error hK hE hs b).trans (rows_budget hY)))

end Sample

theorem approximate {K : ℕ} {R : ℕ → Bool} (hK : Weave.Strong K) (hh : History K R) :
    Approximate K R := by
  obtain ⟨B,hB,h⟩ := hh
  refine ⟨20*B+Sample.budget,?_,?_⟩
  · have ht := tax_pos
    have hc := Sample.charge_nn
    have hb : 0 ≤ Sample.budget := by unfold Sample.budget; positivity
    linarith only [hB,hb]
  intro N hN
  obtain ⟨E,he,hs,hc⟩ := h N hN
  refine ⟨Sample.combined hB hK hN he hs hc true,?_⟩
  have ht := (abs_le.mp (Sample.combined hB hK hN he hs hc false)).2
  change Swing.mass R N - model K N false ≤ _ at ht
  linarith only [ht]

end Ig04Core
