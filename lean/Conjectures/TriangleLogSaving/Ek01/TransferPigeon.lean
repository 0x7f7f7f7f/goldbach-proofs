import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
A total mass lower bound and a uniform fibre upper bound give many
centres in the prescribed interval. Both bounds retain the same W².
-/
open Finset
noncomputable section
namespace EK01

def cutoff (γ Z X W : ℝ) := γ / (560 * Z^2) * X * W^2
def proportion (γ Z : ℝ) := γ / (3920 * Z^2)
def rate (γ Z : ℝ) := γ / (560 * Z^2 * (250 * Z) * 200000000^2)

private theorem distribution {γ Z X W T A H : ℝ}
    (hg : 0 < γ) (hz : 0 < Z) (hx : 0 < X) (hw : 0 < W)
    (ht : T ≤ 140 * Z * X) (hs : γ / 2 * X^2 * W^2 ≤ Z*A)
    (hb : A ≤ T * cutoff γ Z X W + H * (7 * X * W^2)) :
    proportion γ Z * T ≤ H := by
  have hb' : γ / 2 * X^2 * W^2 ≤
      Z * (140 * Z * X * cutoff γ Z X W + H * (7 * X * W^2)) := by
    exact hs.trans (mul_le_mul_of_nonneg_left (hb.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right ht (by unfold cutoff; positivity)) _)) hz.le)
  have h₁ : Z * (140 * Z * X * cutoff γ Z X W) = γ / 4 * X^2 * W^2 := by
    unfold cutoff
    field_simp
    ring
  rw [mul_add, h₁] at hb'
  have h₂ : γ / (28 * Z) * X ≤ H := by
    apply (mul_le_mul_iff_right₀ (show 0 < Z * (7 * X * W^2) by positivity)).mp
    calc
      _ = γ / 4 * X^2 * W^2 := by field_simp; ring
      _ ≤ _ := by linarith only [hb']
  refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ proportion γ Z by unfold proportion; positivity)).trans ?_
  exact (show proportion γ Z * (140 * Z * X) = γ / (28 * Z) * X by
    unfold proportion
    field_simp; ring).trans_le h₂

private theorem sum_budget (I : Finset ℕ) (a : ℕ → ℝ) (l u : ℝ)
    (hu : ∀ n, a n ≤ u) (hl : 0 ≤ l) :
    (∑ n ∈ I, a n) ≤ I.card * l + (I.filter (fun n => l ≤ a n)).card * u := by
  classical
  calc
    _ ≤ ∑ n ∈ I, (l + if l ≤ a n then u else 0) := by
      refine sum_le_sum fun n _ => ?_
      split
      · exact (hu n).trans (le_add_of_nonneg_left hl)
      · rename_i hn
        rw [add_zero]
        exact (lt_of_not_ge hn).le
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul,nsmul_eq_mul]

theorem spread {α : Type} (G : Finset α) (f : α → ℕ) (T : ℕ) {γ Z X W : ℝ}
    (hg : 0 < γ) (hz : 0 < Z) (hx : 0 < X) (hw : 0 < W)
    (ht : (T:ℝ) ≤ 140 * Z * X)
    (hf : ∀ x ∈ G, f x ∈ Ico T (2*T))
    (hs : γ / 2 * X^2 * W^2 ≤ Z * G.card)
    (hb : ∀ n, ((G.filter fun x => f x = n).card : ℝ) ≤ 7 * X * W^2) :
    ∃ H : Finset ℕ, H ⊆ Ico T (2*T) ∧ proportion γ Z * T ≤ H.card ∧
      ∀ n ∈ H, (G.filter fun x => f x = n).Nonempty ∧
        cutoff γ Z X W ≤ ((G.filter fun x => f x = n).card : ℝ) := by
  classical
  let I := Ico T (2*T)
  let a (n : ℕ) : ℝ := (G.filter fun x => f x = n).card
  let c := cutoff γ Z X W
  have hc : 0 < c := by unfold c cutoff; positivity
  refine ⟨I.filter fun n => c ≤ a n, filter_subset _ _, ?_, ?_⟩
  · have hi : I.card = T := by unfold I; rw [Nat.card_Ico]; omega
    have he : (G.card:ℝ) = ∑ n ∈ I, a n := by
      have hm : (G : Set α).MapsTo f I := fun x hx => hf x hx
      rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    have h := sum_budget I a c _ hb hc.le
    rw [← he, hi] at h
    exact distribution hg hz hx hw ht hs h
  intro n hn
  have h : c ≤ a n := (mem_filter.mp hn).2
  exact ⟨card_pos.mp (Nat.cast_pos.mp (hc.trans_le h)),h⟩

theorem rate_bound {γ Z X W l L n : ℝ}
    (hg : 0 < γ) (hz : 0 < Z) (hx : 0 < X) (hl : 0 < l)
    (hL : l ≤ L) (hm : 1 / (200000000*l) ≤ W) (hn : n ≤ 250 * Z * X) :
    rate γ Z * n / L^2 ≤ cutoff γ Z X W := by
  have hr : 0 < rate γ Z := by unfold rate; positivity
  calc
    _ ≤ rate γ Z * (250 * Z * X) / L^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hr.le) (sq_nonneg _)
    _ ≤ rate γ Z * (250 * Z * X) / l^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl.le hL _)
    _ = cutoff γ Z X (1/(200000000*l)) := by
      unfold rate cutoff
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by positivity)

end EK01
