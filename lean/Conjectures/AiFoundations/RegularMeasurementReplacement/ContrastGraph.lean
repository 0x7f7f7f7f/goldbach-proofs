import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastCut

/-! 图上的带偏置绝对值损失。标签可以删成零，并且允许全局任意改写。 -/

noncomputable section
namespace ContrastGraph

open Finset ContrastCut
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V]

def diff (a b : E → V) (g : V → ℝ) (e : E) := g (b e)-g (a e)

def obj (a b : E → V) (p g : V → ℝ) (y : E → ℝ) :=
  (∑ e, |y e-diff a b g e|) + ∑ x, p x*g x

def slope (s : ℝ) := if s = 0 then (1 : ℝ) else 0

def label (s : ℝ) := s = 0 ∨ s = 1 ∨ s = -1

def allowed (s u : ℝ) := (s = 0 ∧ u = 0) ∨ (s = 1 ∧ 0 ≤ u) ∨ (s = -1 ∧ u ≤ 0)

theorem gain {s u : ℝ} (d : ℝ) (h : allowed s u) :
    slope s*|d|+(-s)*d ≤ |u-d|-|u| := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
  · simp [slope]
  · rw [abs_of_nonneg he]
    norm_num [slope]
    linarith only [le_abs_self (u-d)]
  rw [abs_of_nonpos he]
  norm_num [slope]
  linarith only [neg_le_abs (u-d)]

theorem lower_edit (u d : ℝ) : -|d| ≤ |u-d|-|u| := by
  have h := abs_sub_le u d 0
  rw [sub_zero, sub_zero] at h
  linarith only [h]

theorem old_max {s : ℝ} (d : ℝ) (h : label s) :
    slope s*|d|+(-s)*d ≤ |d| := by
  rcases h with rfl | rfl | rfl <;> norm_num [slope] <;>
    linarith only [le_abs_self d, neg_le_abs d]

variable (a b : E → V) (p : V → ℝ) (z : E → ℝ) (bad : Finset E)

def paid (e : E) : ℝ := if e ∈ bad then -1 else slope (z e)
def signCost (e : E) : ℝ := if e ∈ bad then 0 else -z e

theorem cut_edit (hz : ∀ e, label (z e)) (s : Finset V) :
    energy a b (slope ∘ z) (-z) p (mark s) - 2*(bad.card : ℝ) ≤
      energy a b (paid z bad) (signCost z bad) p (mark s) := by
  have h (e) :
      (slope ∘ z) e*|diff a b (mark s) e|+(-z) e*diff a b (mark s) e -
        (if e ∈ bad then 2 else 0) ≤
      paid z bad e*|diff a b (mark s) e|+signCost z bad e*diff a b (mark s) e := by
    by_cases he : e ∈ bad
    · have d : |diff a b (mark s) e| ≤ 1 := by
        unfold diff mark
        split <;> split <;> norm_num
      simp only [paid, signCost, ite_eq_left he, Function.comp_apply, Pi.neg_apply]
      linarith only [old_max (diff a b (mark s) e) (hz e), d]
    simp [paid, signCost, he]
  have hsum := sum_le_sum (s := univ) (fun e _ => h e)
  have n : (∑ e : E, if e ∈ bad then (2 : ℝ) else 0) = 2*(bad.card : ℝ) := by
    rw [← sum_filter, show univ.filter (fun e => e ∈ bad) = bad by ext; simp]
    simp [mul_comm]
  rw [sum_sub_distrib, n] at hsum
  unfold energy
  unfold diff at hsum
  linarith only [hsum]

theorem change (g v : V → ℝ) (u : E → ℝ) (hu : ∀ e ∉ bad, allowed (z e) (u e)) :
    energy a b (paid z bad) (signCost z bad) p v ≤
    obj a b p (g+v) (diff a b g+u) - obj a b p g (diff a b g+u) := by
  have h (e) :
      paid z bad e*|diff a b v e|+signCost z bad e*diff a b v e ≤
       |(diff a b g+u) e-diff a b (g+v) e|-|(diff a b g+u) e-diff a b g e| := by
    rw [show (diff a b g+u) e-diff a b (g+v) e = u e-diff a b v e by
      simp only [diff, Pi.add_apply]; ring]
    simp only [Pi.add_apply, add_sub_cancel_left]
    by_cases he : e ∈ bad
    · simpa [paid, signCost, he] using lower_edit (u e) (diff a b v e)
    simpa [paid, signCost, he] using gain (diff a b v e) (hu e he)
  have hsum := sum_le_sum (s := univ) (fun e _ => h e)
  rw [sum_sub_distrib] at hsum
  unfold energy obj
  simp only [Pi.add_apply, mul_add (p _) _ _, sum_add_distrib]
  simp only [diff, Pi.add_apply, sum_add_distrib] at hsum
  simp only [diff, Pi.add_apply]
  linarith only [hsum]

/-- 全割的严格余量超过两倍改写预算，则同一标签表上对一切允许幅度唯一恢复。 -/
theorem exact (hp : ∑ x, p x = 0) (hz : ∀ e, label (z e)) (r : ℕ) (hr : bad.card ≤ r)
    (hc : ∀ s : Finset V, s.Nonempty → s ≠ univ →
      2*(r : ℝ) < energy a b (slope ∘ z) (-z) p (mark s))
    (g h : V → ℝ) (root : V) (h0 : h root = g root) (ne : h ≠ g)
    (u : E → ℝ) (hu : ∀ e ∉ bad, allowed (z e) (u e)) :
    obj a b p g (diff a b g+u) < obj a b p h (diff a b g+u) := by
  have good (s : Finset V) (hs : s.Nonempty) (ht : s ≠ univ) :
      0 < energy a b (paid z bad) (signCost z bad) p (mark s) := by
    have e : (bad.card : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hc s hs ht, cut_edit a b p z bad hz s, e]
  obtain ⟨v, hv⟩ := Function.ne_iff.mp ne
  have nonconst : (h-g) v ≠ (h-g) root := by simp [h0, sub_ne_zero.mpr hv]
  have strict := positive a b _ _ p hp good (h-g) v root nonconst
  have gap := change a b p z bad g (h-g) u hu
  rw [add_sub_cancel] at gap
  exact sub_pos.mp (strict.trans_le gap)

end ContrastGraph
