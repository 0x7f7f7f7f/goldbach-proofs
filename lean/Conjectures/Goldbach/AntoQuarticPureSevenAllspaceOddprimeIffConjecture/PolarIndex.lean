import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.RealMap

-- SPDX-License-Identifier: Apache-2.0
-- The grid construction is based on ProductGrid by dhw1225,
-- AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715), Apache-2.0.

/-!
# Disjoint angular bins

Choose the mesh to divide π, so the half-open bins of the last coordinate
partition the interval [-π,π). The excluded hyperplanes have measure zero.
-/

open Finset Real Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology
noncomputable section
namespace Quartic7.LogGrid.Coarse
open Semi

abbrev Index := (Bool × Bool) × (Fin 4 → ℤ)
def sg (b : Bool) : ℝ := if b then 1 else -1
def signs (b : Bool × Bool) : Space := pair (sg b.1) (sg b.2) 1
def loc (r : ℝ) (k : Index) : Space := fun i => k.2 i * r
def vertex (r : ℝ) (k : Index) : Space := chart (signs k.1) (loc r k)
def valid (r : ℝ) (k : Index) : Prop :=
  -π ≤ loc r k 3 ∧ loc r k 3 + r ≤ π

def covered (y : Space) : Prop := ∀ i : Fin 4, y i ≠ 0

def logVec (y : Space) : Space :=
  pair (log |y 0|) (log |y 1|) (Complex.log (cx y))
def cellIndex (r : ℝ) (y : Space) : Index :=
  ((decide (0 < y 0),decide (0 < y 1)), fun i => ⌊logVec y i / r⌋)

lemma signs_solid (b : Bool × Bool) : solid (signs b) := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> simp [solid,signs,sg]

lemma vertex_solid (r : ℝ) (k : Index) : solid (vertex r k) :=
  solid_chart (signs_solid _) _

lemma lower {r : ℝ} (hr : 0 < r) (y : Space) (i : Fin 4) :
    loc r (cellIndex r y) i ≤ logVec y i :=
  (le_div_iff₀ hr).mp (Int.floor_le _)

lemma upper {r : ℝ} (hr : 0 < r) (y : Space) (i : Fin 4) :
    logVec y i < loc r (cellIndex r y) i + r := by
  have h := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (logVec y i / r))
  rw [add_mul,one_mul] at h
  exact h

lemma valid_index {r : ℝ} {N : ℕ} (hr : 0 < r) (hn : N * r = π)
    {y : Space} (hy : covered y) : valid r (cellIndex r y) := by
  have ha : logVec y 3 < π := by
    rw [logVec,pair_three,Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hy 3 (Complex.arg_eq_pi_iff.mp h).2
  have hb : -π < logVec y 3 := by rw [logVec,pair_three,Complex.log_im]; exact Complex.neg_pi_lt_arg _
  let k := (cellIndex r y).2 3
  have ha' : (k:ℝ)*r < N*r := (lower hr y 3).trans_lt (ha.trans_eq hn.symm)
  have hb' : -(N:ℝ)*r < (k+1 : ℝ)*r := by
    rw [neg_mul,hn,add_mul,one_mul]
    exact hb.trans (upper hr y 3)
  have h₁ : k < (N : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right ha' hr.le
  have h₂ : -(N:ℤ) < k+1 := by exact_mod_cast lt_of_mul_lt_mul_right hb' hr.le
  change -π ≤ (k:ℝ)*r ∧ (k:ℝ)*r + r ≤ π
  have h₃ : -(N:ℝ) ≤ k := by exact_mod_cast (show -(N:ℤ) ≤ k by omega)
  have h₄ : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ (N:ℤ) by omega)
  rw [← hn,← neg_mul,← one_mul r] -- normalize the angular endpoints
  constructor <;> nlinarith

lemma sg_exp {a : ℝ} (ha : a ≠ 0) : sg (decide (0 < a)) * exp (log |a|) = a := by
  rw [exp_log (abs_pos.mpr ha)]
  by_cases h : 0 < a
  · simp [sg,h,abs_of_pos h]
  · simp [sg,h,abs_of_nonpos (le_of_not_gt h)]

lemma cell_at_index {r : ℝ} (hr : 0 < r) {y : Space} (hy : covered y) :
    y ∈ cell (vertex r (cellIndex r y)) r := by
  refine ⟨logVec y - loc r (cellIndex r y),mem_rect.mpr fun i => ?_,?_⟩
  · rw [Pi.sub_apply]
    exact ⟨sub_nonneg.mpr (lower hr y i),sub_lt_iff_lt_add'.mpr (upper hr y i)⟩
  rw [vertex,← chart_add,add_sub_cancel]
  apply space_ext
  · exact sg_exp (hy 0)
  · exact sg_exp (hy 1)
  · change 1 * Complex.exp (Complex.log (cx y)) = cx y
    rw [one_mul,Complex.exp_log]
    exact fun h => hy 3 (congrArg Complex.im h)

lemma sg_eq {a b : Bool} {s u : ℝ} (h : sg a * exp s = sg b * exp u) : a = b := by
  cases a <;> cases b <;> simp [sg] at h ⊢ <;> linarith [exp_pos s,exp_pos u]

lemma expo_inj_left {s u : Space} (hs : s 3 ∈ Ico (-π) π)
    (hu : u 3 ∈ Ico (-π) π) (he : expo s = expo u) : s = u := by
  apply space_ext
  · exact Real.exp_injective (congrFun he 0)
  · exact Real.exp_injective (congrFun he 1)
  apply neg_injective
  refine Complex.exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ ?_
  · exact neg_lt_neg hs.2
  · simpa using neg_le_neg hs.1
  · exact neg_lt_neg hu.2
  · simpa using neg_le_neg hu.1
  rw [Complex.exp_neg,Complex.exp_neg]
  exact congrArg Inv.inv (congrArg cx he)

lemma angle_mem {r : ℝ} {k : Index} {s : Space} (hk : valid r k) (hs : s ∈ rect 0 r) :
    (loc r k+s) 3 ∈ Ico (-π) π := by
  have hi := mem_rect.mp hs 3
  exact ⟨hk.1.trans (le_add_of_nonneg_right hi.1),(add_lt_add_right hi.2 _).trans_le hk.2⟩

lemma distinct {r : ℝ} (hr : 0 < r) {k l : Index} (hk : valid r k) (hl : valid r l)
    (h : k ≠ l) : Disjoint (cell (vertex r k) r) (cell (vertex r l) r) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨s,hs,rfl⟩ ⟨u,hu,he⟩
  rw [vertex,vertex,← chart_add,← chart_add] at he
  have he' : l.1 = k.1 :=
    Prod.ext (sg_eq (congrFun he 0)) (sg_eq (congrFun he 1))
  rw [he'] at he
  have heq := expo_inj_left (angle_mem hl hu) (angle_mem hk hs)
    (cmul_cancel (signs_solid _) he)
  apply h
  refine Prod.ext he'.symm (funext fun i => ?_)
  have hh := congrFun heq i
  simp only [Pi.add_apply,loc] at hh
  obtain ⟨hs₁,hs₂⟩ := mem_rect.mp hs i
  obtain ⟨hu₁,hu₂⟩ := mem_rect.mp hu i
  have h₁ : (k.2 i:ℝ) < l.2 i+1 := lt_of_mul_lt_mul_right (by linarith) hr.le
  have h₂ : (l.2 i:ℝ) < k.2 i+1 := lt_of_mul_lt_mul_right (by linarith) hr.le
  norm_cast at h₁ h₂
  omega
private lemma coord_zero_volume (i : Fin 4) :
    volume {y : Space | y i = 0} = 0 := by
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
  apply prod_eq_zero (mem_univ i)
  simp [s]

lemma null_uncovered : volume {y : Space | ¬covered y} = 0 := by
  have h : {y : Space | ¬covered y} = ⋃ i : Fin 4, {y : Space | y i = 0} := by
    ext y
    simp [covered]
  rw [h, measure_iUnion_null_iff]
  exact coord_zero_volume

end Quartic7.LogGrid.Coarse
