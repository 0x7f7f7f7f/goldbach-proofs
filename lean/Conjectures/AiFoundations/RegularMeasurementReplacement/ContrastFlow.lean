import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastGraph

/-! 用流量逐项核验最小绝对值估计器。非整数割需求迫使每个割都有未饱和边。 -/

noncomputable section
namespace ContrastFlow

open Finset ContrastGraph ContrastCut
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E]

def bias (root x : V) : ℝ := 1 / Fintype.card V - if x = root then 1 else 0

def divergence (a b : E → V) (f : E → ℝ) (x : V) :=
  ∑ e, ((if b e = x then f e else 0) - (if a e = x then f e else 0))

variable (a b : E → V) (f : E → ℝ) (root : V)

theorem integrate (g : V → ℝ) :
    (∑ x, divergence a b f x * g x) = ∑ e, f e * diff a b g e := by
  simp only [divergence, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [diff, sub_mul, sum_sub_distrib, ite_mul, mul_sub]

theorem generic (s : Finset V) (hs : s.Nonempty) (h : s ≠ univ) (k : ℤ) :
    (∑ x, bias root x * mark s x) ≠ k := by
  have m : s.card < Fintype.card V :=
    by simpa only [card_univ] using card_lt_card (show s ⊂ univ from ssubset_univ_iff.mpr h)
  have lo : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have lt : (s.card : ℝ) < Fintype.card V := by exact_mod_cast m
  have pos : 0 < (Fintype.card V : ℝ) := lo.trans lt
  have small := (div_lt_one pos).mpr lt
  have large := div_pos lo pos
  have val : (∑ x, bias root x * mark s x) =
      (s.card : ℝ)/Fintype.card V - if root ∈ s then 1 else 0 := by
    simp only [bias, sub_mul, sum_sub_distrib]
    congr 1
    · rw [← mul_sum]
      have card : (∑ x, mark s x) = (s.card : ℝ) := by
        unfold mark
        rw [← sum_filter, show univ.filter (fun x => x ∈ s) = s by ext; simp]
        simp
      rw [card]
      ring
    simp [mark]
  rw [val]
  split
  · intro e
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have h2 : k < (0 : ℤ) := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
    omega
  intro e
  have h1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

theorem free (hc : ∀ e, |f e| ≤ 1) (hd : divergence a b f = bias root)
    (s : Finset V) (hs : s.Nonempty) (h : s ≠ univ) :
    ∃ e, |f e| < 1 ∧ mark s (a e) ≠ mark s (b e) := by
  by_contra! he
  have whole (e) : ∃ k : ℤ, f e * diff a b (mark s) e = k := by
    by_cases hh : |f e| < 1
    · exact ⟨0, by simp [diff, he e hh]⟩
    have eq := le_antisymm (hc e) (le_of_not_gt hh)
    have alt : f e = 1 ∨ f e = -1 := by
      rcases le_total 0 (f e) with l | l
      · rw [abs_of_nonneg l] at eq
        exact .inl eq
      rw [abs_of_nonpos l] at eq
      exact .inr (by linarith)
    have side (v) : ∃ k : ℤ, mark s v = k := by
      by_cases hv : v ∈ s
      · exact ⟨1, by simp [mark, hv]⟩
      exact ⟨0, by simp [mark, hv]⟩
    obtain ⟨u, hu⟩ := side (b e)
    obtain ⟨v, hv⟩ := side (a e)
    rcases alt with l | l
    · exact ⟨u-v, by simp [diff, hu, hv, l]⟩
    exact ⟨-(u-v), by simp [diff, hu, hv, l]⟩
  choose k hk using whole
  apply generic root s hs h (∑ e, k e)
  rw [← hd, integrate]
  simp only [hk, Int.cast_sum]

theorem detects (hc : ∀ e, |f e| ≤ 1) (hd : divergence a b f = bias root)
    (v : V → ℝ) (i j : V) (ne : v i ≠ v j) : ∃ e, |f e| < 1 ∧ diff a b v e ≠ 0 := by
  let m := root
  let s := univ.filter fun x => v x = v m
  have hs : s.Nonempty := ⟨m, by simp [s]⟩
  have proper : s ≠ univ := by
    intro h
    have all (x) : v x = v m := (mem_filter.mp (show x ∈ s by rw [h]; simp)).2
    exact ne ((all i).trans (all j).symm)
  obtain ⟨e, he, cross⟩ := free a b f root hc hd s hs proper
  refine ⟨e, he, fun bad => cross ?_⟩
  have eq := sub_eq_zero.mp bad
  simp [mark, s, eq]

theorem compare (hc : ∀ e, |f e| ≤ 1) (hd : divergence a b f = bias root)
    (y : E → ℝ) (v : V → ℝ) :
    (∑ e, f e * y e) ≤ obj a b (bias root) v y := by
  unfold obj
  rw [← hd, integrate, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have he : f e * (y e-diff a b v e) ≤ |y e-diff a b v e| := by
    refine le_of_abs_le ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc e)
  linarith only [he]

/-- 对偶流可行且满足互补关系，即得到所有实势中的唯一最优解。 -/
theorem certified (hc : ∀ e, |f e| ≤ 1) (hd : divergence a b f = bias root)
    (y : E → ℝ) (g : V → ℝ)
    (comp : ∀ e, f e * (y e-diff a b g e) = |y e-diff a b g e|)
    (v : V → ℝ) (hr : v root = g root) (ne : v ≠ g) :
    obj a b (bias root) g y < obj a b (bias root) v y := by
  have vanish (e) (h : |f e| < 1) : y e = diff a b g e := by
    by_contra bad
    have hpos := abs_pos.mpr (sub_ne_zero.mpr bad)
    have small := mul_lt_of_lt_one_left hpos h
    rw [← abs_mul, comp, abs_abs] at small
    exact lt_irrefl _ small
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have nonconst : (v-g) i ≠ (v-g) root := by simp [hr, sub_ne_zero.mpr hi]
  obtain ⟨e, he, change⟩ := detects a b f root hc hd (v-g) i root nonconst
  have bad : y e ≠ diff a b v e := by
    intro good
    apply change
    have eq := (vanish e he).symm.trans good
    simp only [diff, Pi.sub_apply] at *
    linarith only [eq]
  unfold obj
  rw [← hd, integrate, integrate, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_lt_sum
  · intro j _
    have step := mul_le_of_le_one_left (abs_nonneg (y j-diff a b v j)) (hc j)
    rw [← abs_mul] at step
    have bound := le_of_abs_le step
    linarith only [bound, comp j]
  have step := mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr bad)) he
  rw [← abs_mul] at step
  exact ⟨e, mem_univ _, by linarith only [(le_abs_self _).trans_lt step, comp e]⟩

end ContrastFlow
