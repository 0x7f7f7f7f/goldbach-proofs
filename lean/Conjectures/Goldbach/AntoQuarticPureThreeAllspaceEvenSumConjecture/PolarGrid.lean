import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SupplyLaw

-- SPDX-License-Identifier: Apache-2.0
-- Adapts the grid argument of dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ProductGrid.

/-!
The angular coordinate is periodic. Choose the grid width to divide a
full turn, so two overlapping cells must have identical basepoints.
-/

noncomputable section
open MeasureTheory Real Finset Set
open scoped Classical
namespace Quartic3.LogGrid
open Semi

abbrev PolarIndex := (Bool × Bool) × (Fin 4 → ℤ)
def rSign (b : Bool) : ℝ := if b then 1 else -1
def base (b : Bool × Bool) : Space := ![rSign b.1, rSign b.2, 1, 0]
def offset (q : ℝ) (p : Fin 4 → ℤ) : Space := fun i => q * p i
def node (q : ℝ) (p : PolarIndex) := curve (base p.1) (offset q p.2)

@[simp] lemma base_zero (b : Bool × Bool) : base b 0 = rSign b.1 := rfl
@[simp] lemma base_one (b : Bool × Bool) : base b 1 = rSign b.2 := rfl
@[simp] lemma zi_base (b : Bool × Bool) : zi (base b) = 1 := rfl

lemma abs_rSign (b : Bool) : |rSign b| = 1 := by cases b <;> simp [rSign]

lemma node_solid (q : ℝ) (p : PolarIndex) : solid (node q p) :=
  curve_solid (by simp [solid,size,abs_rSign]) _

lemma log_param {x : Space} (hx : solid x) : ∃ b s, curve (base b) s = x := by
  obtain ⟨h₀,h₁,h₂⟩ := (solid_iff _).mp hx
  let b : Bool × Bool := (decide (0 < x 0),decide (0 < x 1))
  let z := Complex.log (zi x)
  let s : Space := ![log |x 0|,log |x 1|,z.re,z.im]
  have h (a : ℝ) (ha : a ≠ 0) : rSign (decide (0 < a)) * exp (log |a|) = a := by
    rw [exp_log (abs_pos.mpr ha)]
    rcases lt_or_gt_of_ne ha with ha|ha
    · simp [rSign,not_lt.mpr ha.le,abs_of_neg ha]
    simp [rSign,ha,abs_of_pos ha]
  refine ⟨b,s,plane_ext ?_ ?_ ?_⟩
  · exact h (x 0) h₀
  · exact h (x 1) h₁
  rw [curve,zi_times,zi_base,one_mul,zi_chart]
  exact Complex.exp_log h₂

lemma cell_at_node {q : ℝ} (hq : 0 < q) {x : Space} (hx : solid x) :
    ∃ p : PolarIndex, x ∈ cell (node q p) q := by
  obtain ⟨b,s,rfl⟩ := log_param hx
  let p : Fin 4 → ℤ := fun i => ⌊s i / q⌋
  refine ⟨(b,p),?_⟩
  rw [node,curve_rect]
  refine ⟨s,mem_rect.mpr fun i => ?_,rfl⟩
  have hl := (le_div_iff₀ hq).mp (Int.floor_le (s i/q))
  have hu := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one (s i/q))
  change q * (⌊s i/q⌋:ℝ) ≤ s i ∧ s i < q * (⌊s i/q⌋:ℝ) + q
  constructor <;> linarith only [hl,hu]

private lemma rem_eq {q x y : ℝ} (hq : 0 < q) (hx : 0 ≤ x ∧ x < q)
    (hy : 0 ≤ y ∧ y < q) (a b : ℤ) (h : q*a + x = q*b + y) : x = y := by
  have h₁ : (a:ℝ) < b + 1 := lt_of_mul_lt_mul_left
    (by linarith only [hx.1,hy.2,h]) hq.le
  have h₂ : (b:ℝ) < a + 1 := lt_of_mul_lt_mul_left
    (by linarith only [hy.1,hx.2,h]) hq.le
  norm_cast at h₁ h₂
  have : a = b := by omega
  rwa [this,add_right_inj] at h

private lemma curve_lifts {b c : Bool × Bool} {x y : Space}
    (he : curve (base b) x = curve (base c) y) :
    x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ ∃ n : ℤ, x 3 = y 3 + n*(2*Real.pi) := by
  have h₀ := congrArg abs (congrFun he 0)
  have h₁ := congrArg abs (congrFun he 1)
  simp only [curve,times0,times1,chart0,chart1,base_zero,base_one,abs_mul,abs_rSign,
    abs_of_pos (exp_pos _),one_mul] at h₀ h₁
  have h₂ := congrArg zi he
  simp only [curve,zi_times,zi_base,zi_chart,one_mul,Complex.exp_eq_exp_iff_exists_int] at h₂
  obtain ⟨n,hn⟩ := h₂
  refine ⟨exp_injective h₀,exp_injective h₁,?_,n,?_⟩
  · simpa using congrArg Complex.re hn
  simpa using congrArg Complex.im hn

lemma nodes_disjoint {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : q*m = 2*Real.pi)
    {p l : PolarIndex} (hne : node q p ≠ node q l) :
    Disjoint (cell (node q p) q) (cell (node q l) q) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_cell.mp hz
  obtain ⟨y,hy,he⟩ := mem_cell.mp hz'
  have hh := he
  simp only [node,← curve_add] at hh
  obtain ⟨h₀,h₁,h₂,n,hn⟩ := curve_lifts hh
  simp only [Pi.add_apply,offset] at h₀ h₁ h₂ hn
  have h₃ : q * (l.2 3:ℝ) + y 3 = q * ((p.2 3 + n * m:ℤ):ℝ) + x 3 := by
    rw [← hm] at hn
    push_cast
    linarith only [hn]
  have hyx : y = x := by
    funext i
    fin_cases i
    · exact rem_eq hq (hy 0) (hx 0) _ _ h₀
    · exact rem_eq hq (hy 1) (hx 1) _ _ h₁
    · exact rem_eq hq (hy 2) (hx 2) _ _ h₂
    · exact rem_eq hq (hy 3) (hx 3) _ _ h₃

  apply hne
  rw [hyx,curve,curve,times_comm _ (chart x),times_comm (node q p)] at he
  apply (mulEquiv (chart_solid x)).injective
  simpa using he.symm

lemma coord_zero_volume (i : Fin 4) : volume {y : Space | y i = 0} = 0 := by
  let s (j : Fin 4) : Set ℝ := if j = i then {0} else Set.univ
  have he : {y : Space | y i = 0} = Set.pi Set.univ s := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hy j
      by_cases h : j = i
      · simp [s,h,hy]
      · simp [s,h]
    · intro hy
      simpa [s] using hy i
  rw [he, volume_pi_pi]
  apply prod_eq_zero (Finset.mem_univ i)
  simp [s]

lemma null_nonsolid : volume {y : Space | ¬solid y} = 0 := by
  refine measure_mono_null (t:=⋃ i : Fin 4, {y : Space | y i = 0}) ?_
    (measure_iUnion_null_iff.mpr coord_zero_volume)
  intro x hx
  by_contra hn
  have hh (i : Fin 4) : x i ≠ 0 := fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
  exact hx ((solid_iff x).mpr ⟨hh 0,hh 1,fun h => hh 2 (congrArg Complex.re h)⟩)

lemma times_bound (x y : Space) : ‖times x y‖ ≤ 4 * ‖x‖ * ‖y‖ := by
  have h (i : Fin 4) : ‖x i * y i‖ ≤ 4 * ‖x‖ * ‖y‖ := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm x i).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))) (norm_le_pi_norm y i)
      (norm_nonneg _) (by positivity)
  have hz : ‖zi x * zi y‖ ≤ 4*‖x‖*‖y‖ := by
    rw [norm_mul]
    exact (mul_le_mul (zi_bound x) (zi_bound y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (Real.norm_eq_abs _).symm.le.trans (h 0)
  · exact (Real.norm_eq_abs _).symm.le.trans (h 1)
  · exact (Complex.abs_re_le_norm _).trans hz
  · exact (Complex.abs_im_le_norm _).trans hz

lemma curve_distance {v s u : Space} (hd : ‖s-u‖ ≤ chartRadius) :
    ‖curve v s - curve v u‖ ≤ 8*‖curve v u‖*‖s-u‖ := by
  have h := chart_lipschitz hd (show ‖(0:Space)‖ ≤ chartRadius by simpa using chartScale.positive.le)
  rw [chart_zero,sub_zero] at h
  have he : curve v s - curve v u = times (curve v u) (chart (s-u) - ident) := by
    rw [times_sub,times_ident,←show curve (curve v u) (s-u) = times (curve v u) (chart (s-u)) from rfl,
      ←curve_add,add_sub_cancel]
  rw [he]
  refine (times_bound ..).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*‖curve v u‖)).trans_eq (by ring)

lemma dist_in_cell {v x y : Space} {q B : ℝ} (hq : q ≤ chartRadius/4)
    (hx : x ∈ cell v q) (hy : y ∈ cell v q) (hxy : ‖y‖ ≤ B) :
    dist x y ≤ 16*B*q := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨s,hs,rfl⟩ := hy
  have h : ‖u-s‖ ≤ 2*q := by linarith only [rect_norm hu,rect_norm hs,norm_sub_le u s]
  rw [dist_eq_norm]
  refine (curve_distance (by linarith only [h,hq,chartScale.positive])).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 8)) h
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hxy))).trans_eq (by ring)

end Quartic3.LogGrid
end
