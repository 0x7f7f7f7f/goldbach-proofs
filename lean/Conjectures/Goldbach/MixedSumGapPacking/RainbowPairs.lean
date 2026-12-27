import Conjectures.Goldbach.MixedSumGapPacking.PairedAvoidance
import Mathlib.Tactic.LinearCombination

/-!
和值表、间距表可混合使用。顶点代表请求，不要求参数各不相同。
和值表可以把一个无序对的两端都列为参数，间距表只列起点。
-/

open Finset MixedSumGapPackingReciprocalSelection
noncomputable section
namespace MixedSumGapPackingRainbowPairs

variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- 为真时第二个数是指定和值的补数，为假时是加上指定间距。 -/
def mate (isSum : Bool) (b x : R) : R := if isSum then b-x else x+b

def pair (isSum : Bool) (b x : R) : Finset R := {x, mate isSum b x}

/-- 反向的两条禁差。 -/
theorem differences {i j : V} (hne : i ≠ j) (u v : R) :
    Safe (fun _ : V => (1 : R)) (incidence i j)
      (fun x => x i - x j ≠ u ∧ x j - x i ≠ v) := by
  simpa [sub_eq_add_neg] using
    (affine_pair (fun _ : V => (1 : R)) hne one_ne_zero (-1) u v)

/-- 两条禁和。 -/
theorem sums {i j : V} (hne : i ≠ j) (u v : R) :
    Safe (fun _ : V => (1 : R)) (incidence i j)
      (fun x => x i + x j ≠ u ∧ x j + x i ≠ v) := by
  simpa using (affine_pair (fun _ : V => (1 : R)) hne one_ne_zero 1 u v)

/-- 不论是哪两类请求，四种碰撞总能两两合并。 -/
theorem one_edge {i j : V} (hne : i ≠ j) (s t : Bool) (a b : R) :
    Safe (fun _ : V => (1 : R)) (incidence i j + incidence i j)
      (fun x => Disjoint (pair s a (x i)) (pair t b (x j))) := by
  cases s <;> cases t
  · apply ((differences hne 0 (a-b)).and (differences hne b a)).mono
    intro x hx
    simp only [pair, mate, Bool.false_eq_true, ↓reduceIte, disjoint_insert_left,
      disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨fun h => hx.1.1 (by rw [h, sub_self]), fun h => hx.2.1 (by rw [h]; ring)⟩,
      fun h => hx.2.2 (by rw [← h]; ring), fun h => hx.1.2 (by linear_combination -h)⟩
  · apply ((differences hne 0 a).and (sums hne b (b-a))).mono
    intro x hx
    simp only [pair, mate, Bool.false_eq_true, ↓reduceIte, disjoint_insert_left,
      disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨fun h => hx.1.1 (by rw [h, sub_self]), fun h => hx.2.1 (by rw [h]; ring)⟩,
      fun h => hx.1.2 (by rw [← h]; ring), fun h => hx.2.2 (by linear_combination h)⟩
  · apply ((differences hne 0 (-b)).and (sums hne a (a-b))).mono
    intro x hx
    simp only [pair, mate, Bool.false_eq_true, ↓reduceIte, disjoint_insert_left,
      disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨fun h => hx.1.1 (by rw [h, sub_self]), fun h => hx.1.2 (by rw [h]; ring)⟩,
      fun h => hx.2.1 (by rw [← h]; ring), fun h => hx.2.2 (by linear_combination -h)⟩
  · apply ((differences hne 0 (b-a)).and (sums hne b a)).mono
    intro x hx
    simp only [pair, mate, ↓reduceIte, disjoint_insert_left, disjoint_singleton_left,
      mem_insert, mem_singleton, not_or]
    exact ⟨⟨fun h => hx.1.1 (by rw [h, sub_self]), fun h => hx.2.1 (by rw [h]; ring)⟩,
      fun h => hx.2.2 (by rw [← h]; ring), fun h => hx.1.2 (by linear_combination h)⟩

/-- 冲突图上每个顶点只按自身的度数付出候选。 -/
theorem on_graph [Finite V] {E : Type} (edges : Finset E) (l r : E → V)
    (hne : ∀ e ∈ edges, l e ≠ r e) (s : V → Bool) (b : V → R) (S : V → Finset R)
    (hs : ∀ i, 2 * (∑ e ∈ edges, incidence (l e) (r e)) i < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ ∀ e ∈ edges,
      Disjoint (pair (s (l e)) (b (l e)) (x (l e))) (pair (s (r e)) (b (r e)) (x (r e))) := by
  have h := Safe.all (w := fun _ : V => (1 : R)) edges
    (fun e => incidence (l e) (r e) + incidence (l e) (r e))
    (fun e x => Disjoint (pair (s (l e)) (b (l e)) (x (l e)))
      (pair (s (r e)) (b (r e)) (x (r e))))
    (fun e he => one_edge (hne e he) _ _ _ _)
  apply h.choose (fun _ => one_pos) S
  intro i
  rw [sum_add_distrib, Finsupp.add_apply, ← two_mul]
  exact hs i

section Complete
variable [Fintype V] [LinearOrder V]

def upper (V : Type) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  univ.filter (fun e => e.1 < e.2)

theorem upper_incidence (i : V) :
    (∑ e ∈ upper V, incidence e.1 e.2) i = Fintype.card V - 1 := by
  rw [Finsupp.finsetSum_apply, upper, sum_filter, Fintype.sum_prod_type]
  have h (a b : V) :
      (if a < b then (incidence a b) i else 0) =
      (if a = i then (if i < b then 1 else 0) else 0) +
      (if b = i then (if a < i then 1 else 0) else 0) := by
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [incidence, ha, hb]
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun a b => if a = i then (if i < b then 1 else 0) else 0)]
  simp only [Fintype.sum_ite_eq', ← sum_add_distrib]
  calc
    _ = ∑ a : V, if a = i then (0 : ℕ) else 1 := by
      apply sum_congr rfl
      intro a _
      grind
    _ = _ := by
      rw [← sum_erase univ (a := i) (f := fun a => if a = i then (0 : ℕ) else 1) (by simp)]
      rw [sum_congr rfl (g := fun _ => (1 : ℕ)) (fun a ha => by
        rw [ite_eq_right (mem_erase.mp ha).1])]
      simp

end Complete

/-- 所有请求都必须互不共点。这里计算的是每张表的定向参数个数。 -/
theorem complete [Fintype V] (s : V → Bool) (b : V → R) (S : V → Finset R)
    (hs : ∀ i, 2 * (Fintype.card V - 1) < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ ∀ i j, i ≠ j →
      Disjoint (pair (s i) (b i) (x i)) (pair (s j) (b j) (x j)) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨x, hx, he⟩ := on_graph (upper V) Prod.fst Prod.snd
    (fun _ h => ne_of_lt (mem_filter.mp h).2) s b S (fun i => by
      rw [upper_incidence]; exact hs i)
  refine ⟨x, hx, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact he (i,j) (mem_filter.mpr ⟨mem_univ _, h⟩)
  · exact (he (j,i) (mem_filter.mpr ⟨mem_univ _, h⟩)).symm

end MixedSumGapPackingRainbowPairs
