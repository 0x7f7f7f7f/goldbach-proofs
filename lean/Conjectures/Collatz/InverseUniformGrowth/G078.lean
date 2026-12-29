import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
section
 



noncomputable section

namespace Ternary.Pressure

open Finset

variable {ι : Type*} [Fintype ι]

def weighted (z x : ι → ℝ) : ℝ := ∑ i, z i * x i

def fractional (x : ι → ℝ) : Finset ι :=
  univ.filter (fun i => x i ≠ 0 ∧ x i ≠ 1)

def InBox (x : ι → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

variable [DecidableEq ι]


 
def Selects (z : ι → ℝ) (M T : ℝ) (x : ι → ℝ) : Prop :=
  ∃ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
    (∀ i, (∑ S with i ∈ S, p S) = x i) ∧
    ∀ S, 0 < p S → |(∑ i ∈ S, z i) - T| ≤ M

def vertex (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0

variable {z x y f : ι → ℝ} {M T : ℝ}

theorem point_law (A : Finset ι) (h : |(∑ i ∈ A, z i) - T| ≤ M) :
    Selects z M T (vertex A) := by
  refine ⟨fun S => if S = A then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro S
    by_cases he : S = A <;> simp [he]
  · simp
  · intro i
    simp [vertex]
  · intro S hS
    by_cases he : S = A
    · exact he.symm ▸ h
    · simp [he] at hS

theorem mix_laws {α β : ℝ} (hx : Selects z M T x) (hy : Selects z M T y)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1)
    (hm : ∀ i, f i = α * x i + β * y i) :
    Selects z M T f := by
  obtain ⟨p, hp, hp1, hpi, hps⟩ := hx
  obtain ⟨q, hq, hq1, hqi, hqs⟩ := hy
  refine ⟨fun S => α * p S + β * q S, ?_, ?_, ?_, ?_⟩
  · exact fun S => add_nonneg (mul_nonneg ha (hp S)) (mul_nonneg hb (hq S))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp1, hq1, mul_one, mul_one, hab]
  · intro i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hpi i, hqi i, hm i]
  · intro S hs
    rcases (hp S).eq_or_lt with hp0 | hp0
    · rcases (hq S).eq_or_lt with hq0 | hq0
      · simp [← hp0, ← hq0] at hs
      · exact hqs S hq0
    · exact hps S hp0


 
theorem round_last (hx : InBox x) (hz : ∀ i, 0 ≤ z i)
    (hm : 0 ≤ M) (hb : ∀ i, z i ≤ M) (hc : (fractional x).card ≤ 1) :
    Selects z M (weighted z x) x := by
  let A := univ.filter (fun i => x i = 1)
  let B := univ.filter (fun i => x i ≠ 0)
  have ha : (∑ i ∈ A, z i) ≤ weighted z x := by
    unfold A weighted
    rw [sum_filter]
    refine sum_le_sum ?_
    intro i _
    split
    · next h => rw [h, mul_one]
    · exact mul_nonneg (hz i) (hx i).1
  have hc' : weighted z x ≤ ∑ i ∈ B, z i := by
    unfold B weighted
    rw [sum_filter]
    refine sum_le_sum ?_
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · rw [ite_eq_left hi]
      exact mul_le_of_le_one_right (hz i) (hx i).2
  have hg : (∑ i ∈ B, z i) - (∑ i ∈ A, z i) ≤ M := by
    calc
      _ = ∑ i ∈ fractional x, z i := by
        unfold A B fractional
        rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
        refine sum_congr rfl ?_
        intro i _
        by_cases h0 : x i = 0
        · simp [h0]
        · by_cases h1 : x i = 1 <;> simp [h0, h1]
      _ ≤ (fractional x).card • M :=
        sum_le_card_nsmul _ _ _ (fun i _ => hb i)
      _ ≤ M := by
        rw [nsmul_eq_mul]
        exact mul_le_of_le_one_left hm (by exact_mod_cast hc)
  have ht : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i ∈ fractional x, x i = t := by
    by_cases hn : (fractional x).Nonempty
    · obtain ⟨j, hj⟩ := hn
      exact ⟨x j, (hx j).1, (hx j).2, fun i hi =>
        congrArg x (card_le_one.mp hc i hi j hj)⟩
    · exact ⟨0, le_rfl, zero_le_one, fun i hi => (hn ⟨i, hi⟩).elim⟩
  obtain ⟨t, ht0, ht1, he⟩ := ht
  have hA : Selects z M (weighted z x) (vertex A) := by
    apply point_law
    rw [abs_le]
    constructor <;> linarith only [ha, hc', hg, hm]
  have hB : Selects z M (weighted z x) (vertex B) := by
    apply point_law
    rw [abs_le]
    constructor <;> linarith only [ha, hc', hg, hm]
  refine mix_laws hA hB (sub_nonneg.mpr ht1) ht0 (by ring) ?_
  intro i
  by_cases h0 : x i = 0
  · simp [vertex, A, B, h0]
  · by_cases h1 : x i = 1
    · simp [vertex, A, B, h1]
    · have hi := he i (mem_filter.mpr ⟨mem_univ _, h0, h1⟩)
      simpa [vertex, A, B, h0, h1] using hi

end Ternary.Pressure
end
end

section
 



noncomputable section

namespace Ternary.Pressure

open Finset


 
def reach (x h : ℝ) : ℝ := if 0 < h then (1 - x) / h else x / (-h)

theorem reach_endpoint {x h : ℝ} (hx : 0 < x) (hu : x < 1) (hh : h ≠ 0) :
    0 < reach x h ∧ (x + reach x h * h = 0 ∨ x + reach x h * h = 1) := by
  unfold reach
  split
  · next hp =>
    refine ⟨div_pos (sub_pos.mpr hu) hp, Or.inr ?_⟩
    rw [div_mul_cancel₀ _ hh]
    ring
  · next hn =>
    have hp := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hh)
    refine ⟨div_pos hx hp, Or.inl ?_⟩
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hh, add_neg_cancel]

theorem reach_box {x h t : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hh : h ≠ 0)
    (ht : 0 ≤ t) (hb : t ≤ reach x h) : 0 ≤ x + t * h ∧ x + t * h ≤ 1 := by
  unfold reach at hb
  split at hb
  · next hp =>
    have h₁ := (le_div_iff₀ hp).mp hb
    exact ⟨add_nonneg hx (mul_nonneg ht hp.le), by linarith only [h₁]⟩
  · next hn =>
    have hp := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hh)
    have h₁ := (le_div_iff₀ hp).mp hb
    have h₂ := mul_nonneg ht hp.le
    constructor <;> linarith only [hu, h₁, h₂]

variable {ι : Type*} [Fintype ι] {z x h : ι → ℝ}

def move (x h : ι → ℝ) (t : ℝ) (i : ι) : ℝ := x i + t * h i

theorem move_weight (x : ι → ℝ) (hz : weighted z h = 0) (t : ℝ) :
    weighted z (move x h t) = weighted z x := by
  calc
    _ = weighted z x + t * weighted z h := by
      unfold weighted move
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [hz, mul_zero, add_zero]


 
theorem hit_face (hx : InBox x) (hn : ∃ i, h i ≠ 0)
    (hs : ∀ i, h i ≠ 0 → i ∈ fractional x) :
    ∃ t : ℝ, 0 < t ∧ InBox (move x h t) ∧
      (fractional (move x h t)).card < (fractional x).card := by
  let S := univ.filter (fun i => h i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  obtain ⟨k, hk, hmin⟩ := exists_min_image S (fun i => reach (x i) (h i)) hS
  have hk' : h k ≠ 0 := (mem_filter.mp hk).2
  obtain ⟨hk₀, hk₁⟩ := (mem_filter.mp (hs k hk')).2
  have hkpos := lt_of_le_of_ne (hx k).1 (Ne.symm hk₀)
  have hklt := lt_of_le_of_ne (hx k).2 hk₁
  obtain ⟨ht, hend⟩ := reach_endpoint hkpos hklt hk'
  let t := reach (x k) (h k)
  refine ⟨t, ht, ?_, ?_⟩
  · intro i
    by_cases hi : h i = 0
    · simpa [move, hi] using hx i
    · exact reach_box (hx i).1 (hx i).2 hi ht.le (hmin i (mem_filter.mpr ⟨mem_univ i, hi⟩))
  · have sub : fractional (move x h t) ⊆ fractional x := by
      intro i hi
      by_cases he : h i = 0
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [move, he] using (mem_filter.mp hi).2
      · exact hs i he
    refine card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨k, hs k hk', ?_⟩)
    intro hmem
    obtain ⟨h₀, h₁⟩ := (mem_filter.mp hmem).2
    exact hend.elim h₀ h₁


 
theorem balanced_direction [DecidableEq ι] (z : ι → ℝ) (hc : 1 < (fractional x).card) :
    ∃ h : ι → ℝ, (∃ i, h i ≠ 0) ∧ (∀ i, h i ≠ 0 → i ∈ fractional x) ∧
      weighted z h = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc
  by_cases hz : z i = 0
  · refine ⟨fun k => if k = i then 1 else 0, ⟨i, by simp⟩, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · exact hki.symm ▸ hi
      · simp [hki] at hk
    · simp [weighted, mul_ite, hz]
  · refine ⟨fun k => (if k = i then z j else 0) - (if k = j then z i else 0),
      ⟨j, by simp [hij.symm, hz]⟩, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · exact hki.symm ▸ hi
      by_cases hkj : k = j
      · exact hkj.symm ▸ hj
      · simp [hki, hkj] at hk
    · simp [weighted, mul_sub, mul_ite, sum_sub_distrib, mul_comm]

end Ternary.Pressure
end
end

section
 



noncomputable section

namespace Ternary.Pressure

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]



 
theorem arbitrary_marginals (z : ι → ℝ) {M : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hm : 0 ≤ M) (hb : ∀ i, z i ≤ M) :
    ∀ x : ι → ℝ, InBox x → Selects z M (weighted z x) x := by
  intro x
  induction x using (measure (fun v : ι → ℝ => (fractional v).card)).wf.induction with
  | h x ih =>
    intro hx
    rcases le_or_gt (fractional x).card 1 with hc | hc
    · exact round_last hx hz hm hb hc
    obtain ⟨h, hn, hs, hw⟩ := balanced_direction z hc
    obtain ⟨a, ha, hxa, hca⟩ := hit_face hx hn hs
    have hn' : ∃ i, -h i ≠ 0 := by
      obtain ⟨i, hi⟩ := hn
      exact ⟨i, neg_ne_zero.mpr hi⟩
    have hs' (i : ι) (hi : -h i ≠ 0) : i ∈ fractional x :=
      hs i (neg_ne_zero.mp hi)
    have hw' : weighted z (fun i => -h i) = 0 := by
      unfold weighted at hw ⊢
      simp only [mul_neg, sum_neg_distrib, hw, neg_zero]
    obtain ⟨b, hb', hxb, hcb⟩ := hit_face (h := fun i => -h i) hx hn' hs'
    have hA := ih (move x h a) hca hxa
    have hB := ih (move x (fun i => -h i) b) hcb hxb
    rw [move_weight x hw] at hA
    rw [move_weight x hw'] at hB
    have hp := add_pos ha hb'
    refine mix_laws hA hB (div_pos hb' hp).le (div_pos ha hp).le ?_ ?_
    · rw [← add_div, add_comm b a, div_self hp.ne']
    · intro i
      unfold move
      field_simp
      ring


 
theorem selector (z : ι → ℝ) {M θ : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hm : 0 ≤ M) (hb : ∀ i, z i ≤ M) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      (∀ i, (∑ S with i ∈ S, p S) = θ) ∧
      ∀ S, 0 < p S → |(∑ i ∈ S, z i) - θ * ∑ i, z i| ≤ M := by
  have h := arbitrary_marginals z hz hm hb (fun _ => θ) (fun _ => hθ)
  have he : weighted z (fun _ => θ) = θ * ∑ i, z i := by
    rw [weighted, ← sum_mul, mul_comm]
  rw [he] at h
  exact h

 
theorem selector_max [Nonempty ι] (z : ι → ℝ) {θ : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      (∀ i, (∑ S with i ∈ S, p S) = θ) ∧
      ∀ S, 0 < p S →
        |(∑ i ∈ S, z i) - θ * ∑ i, z i| ≤ univ.sup' univ_nonempty z := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hb (j : ι) : z j ≤ univ.sup' univ_nonempty z := le_sup' z (mem_univ j)
  exact selector z hz ((hz i).trans (hb i)) hb hθ

 
theorem balanced_subset [Nonempty ι] (z : ι → ℝ) {θ : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      (∀ i, (∑ S with i ∈ S, p S) = θ) ∧
      ∀ S, 0 < p S →
        θ * (∑ i, z i) - univ.sup' univ_nonempty z ≤ ∑ i ∈ S, z i := by
  obtain ⟨p, hp, h1, hi, hs⟩ := selector_max z hz hθ
  refine ⟨p, hp, h1, hi, ?_⟩
  intro S hS
  linarith only [(abs_le.mp (hs S hS)).1]

end Ternary.Pressure
end
end
