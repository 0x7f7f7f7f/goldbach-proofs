import Conjectures.TriangleLogSaving.Rv01.DiskAxis
import Conjectures.TriangleLogSaving.Rv01.CPhaseRows
import Conjectures.TriangleLogSaving.Rv01.EnergyDefs

noncomputable section
namespace TriangleRv01.Circle
open Osc Low Complex MeasureTheory Finset
open scoped Classical
variable {c : Case}

structure Plan (c : Case) where
  e : Setup c
  prev : e.q = c.p - 1
  xbig : 1000 ≤ c.b.x
  D : Room c

namespace Plan
variable (a : Plan c)
abbrev rows (_a : Plan c) := c.band 0 c.H
abbrev high (_a : Plan c) := c.band c.Y c.H
abbrev tail := a.e.layers.erase 0

lemma row_mem {r : ℕ} (hr : r ∈ a.rows) :
    1 ≤ r ∧ r ≤ c.K ∧ PrimeRows.free c.p r :=
  let h := band_mem.mp hr
  ⟨h.1,h.2.1,h.2.2.1⟩

lemma high_subset : a.high ⊆ a.rows := by
  intro r hr
  obtain ⟨h₁,h₂,h₃,_,hu⟩ := band_mem.mp hr
  exact band_mem.mpr ⟨h₁,h₂,h₃,Real.log_natCast_nonneg _,hu⟩

lemma high_ne {r : ℕ} (hr : r ∈ a.high) : r ≠ 1 := by
  intro h
  subst r
  have hl := (band_mem.mp hr).2.2.2.1
  rw [Nat.cast_one,Real.log_one] at hl
  linarith [a.D.ylo,a.D.zlo]

lemma tail_card : (a.tail.card:ℝ) ≤ c.b.x := by
  have hs : a.tail ⊆ range (depth c + 1) := fun _ h =>
    (mem_filter.mp (mem_of_mem_erase h)).1
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_range,Nat.cast_add,Nat.cast_one] at h
  rw [a.D.link]
  exact h.trans (a.D.b.add_le a.D.depth_hi a.D.b.w0.ge (by decide) (by decide))

def V (U : ℕ → ℕ → ℂ) := ∑ r ∈ a.high, ‖U r 0‖^2

structure Estimates (U : ℕ → ℕ → ℂ) : Prop where
  central : ∀ r ∈ a.high, ‖U r 0‖ ≤ 1/1000
  bound : ∀ k ∈ a.tail, ∑ r ∈ a.rows, ‖U r k‖^2 ≤ c.b.x*(1+a.V U)
  inactive : ∀ r ∈ a.rows, ∀ k ∈ a.e.layers, c.K < r*c.p^k → U r k = 0

def d (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) :=
  ∑ k ∈ a.tail, ‖z‖^k * ‖U r k‖

def toll (U : ℕ → ℕ → ℂ) (r : ℕ) :=
  (if r=1 then (1:ℝ) else 0) - (if r ∈ a.high then ‖U r 0‖^2 else 0)/16

lemma total_toll (U : ℕ → ℕ → ℂ) :
    ∑ r ∈ a.rows, a.toll U r ≤ 1 - a.V U / 16 := by
  have hh : a.rows.filter (· ∈ a.high) = a.high := by
    ext r
    exact mem_filter.trans (and_iff_right_of_imp (fun h => a.high_subset h))
  simp only [toll,sum_sub_distrib,← sum_div,← sum_filter,hh,V]
  simp [filter_eq']
  split <;> simp

include a in
private lemma radius_small {z : ℂ} (hz : ‖z‖ = c.b.w (-3)) :
    ‖z‖^2 * c.b.x * (c.b.x * c.b.x) ≤ 1/1000 := by
  rw [hz,← c.b.w1,c.b.pow,c.b.prod,c.b.prod,c.b.prod]
  have hx := a.xbig
  refine (c.b.le (j:=-1) (by decide)).trans ?_
  rw [← c.b.inv,c.b.w1,one_div]
  exact inv_anti₀ (by norm_num) hx

lemma budget {U : ℕ → ℕ → ℂ} (h : a.Estimates U) {z : ℂ}
    (hz : ‖z‖ = c.b.w (-3)) : ∑ r ∈ a.rows, (a.toll U r + 7*(a.d U z r)^2) ≤ 2 := by
  have hn : 0 ≤ a.V U := sum_nonneg fun _ _ => sq_nonneg _
  have hp := c.b.pos
  have hm : ∑ k ∈ a.tail, (‖z‖^k)^2 ≤ c.b.x*‖z‖^2 := by
    refine (sum_le_card_nsmul _ _ (‖z‖^2) ?_).trans ?_
    · intro k hk
      have hk' := (mem_erase.mp hk).1
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_of_le_one (norm_nonneg z) (hz.le.trans (c.b.small (by decide))) hk') _
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a.tail_card (sq_nonneg _)
  have hv : ∑ r ∈ a.rows, (∑ k ∈ a.tail, ‖U r k‖^2) ≤ c.b.x * (c.b.x*(1+a.V U)) := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ h.bound).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a.tail_card (by positivity)
  have ht : ∑ r ∈ a.rows, (a.d U z r)^2 ≤ 1/1000*(1+a.V U) := by
    calc
      _ ≤ ∑ r ∈ a.rows, (∑ k ∈ a.tail, (‖z‖^k)^2) * ∑ k ∈ a.tail, ‖U r k‖^2 :=
        sum_le_sum fun r _ => sum_mul_sq_le_sq_mul_sq _ (fun k => ‖z‖^k) (fun k => ‖U r k‖)
      _ ≤ (c.b.x*‖z‖^2) * (c.b.x*(c.b.x*(1+a.V U))) := by
        rw [← mul_sum]
        exact mul_le_mul hm hv (by positivity) (by positivity)
      _ = ‖z‖^2*c.b.x*(c.b.x*c.b.x)*(1+a.V U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (a.radius_small hz) (by positivity)
  rw [sum_add_distrib,← mul_sum]
  linarith only [a.total_toll U,ht,hn]

end Plan
end TriangleRv01.Circle
end
