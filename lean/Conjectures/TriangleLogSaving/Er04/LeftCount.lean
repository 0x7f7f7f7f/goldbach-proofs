import Conjectures.TriangleLogSaving.Er04.Witness
import Conjectures.TriangleLogSaving.Er04.Fibre
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

namespace ER4
open Finset

theorem event_info {T : ℕ} {α : ℝ} {z : Tag × ℕ} (ht : 2 ≤ T)
    (h : z ∈ events T α) : z.1 ∈ tags T ∧ 1 ≤ z.2 ∧ z.2 ≤ T^2 := by
  rcases mem_union.mp h with h | h
  · obtain ⟨hx,hk⟩ := mem_product.mp h
    refine ⟨tag_mem (mem_filter.mp hx).1,?_⟩
    rw [mem_singleton.mp hk]
    exact ⟨le_rfl,one_le_pow₀ (by omega)⟩
  · obtain ⟨hx,hk⟩ := mem_product.mp h
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hk).1
    exact ⟨hx,by omega,hb⟩

/-- Cover every edge with an unstable first cofactor by a tag, an extra
divisor and the tag on the other side. Multiple witnesses only enlarge
the upper bound. -/
theorem count_left (n : ℕ) (B α : ℝ) (ht : 2 ≤ cut n) (hB : 1 ≤ B)
    (hs : sigma n (cut n) ≤ B) (hα : α < 1)
    (F : Finset Edge) (hF : ∀ e ∈ F, Fit n e) (hu : ∀ e ∈ F, ¬ Stable n α e.1.1) :
    (F.card : ℝ) * (Real.log (cut n))^2 ≤
      6000000 * B^2 * (n : ℝ) *
        ((∑ z ∈ events (cut n) α, wt z.1 / (z.2 : ℝ)) * (∑ y ∈ tags (cut n), wt y)) := by
  let J := events (cut n) α ×ˢ tags (cut n)
  let part := fun j : (Tag × ℕ) × Tag => F.filter fun e =>
    col n e = (label j.1.1,label j.2) ∧ den j.1.1 * j.1.2 ∣ e.1.1
  have hcover : F ⊆ J.biUnion part := by
    intro e he
    obtain ⟨x,hx,ha⟩ := (hF e he).left
    obtain ⟨y,hy,hb⟩ := (hF e he).right
    obtain ⟨k,hk,hd⟩ := event_of_unstable ht hα hx ha (hu e he)
    exact mem_biUnion.mpr ⟨((x,k),y),mem_product.mpr ⟨hk,hy⟩,
      mem_filter.mpr ⟨he,Prod.ext ha hb,hd⟩⟩
  have hc : (F.card : ℝ) ≤ ∑ j ∈ J, ((part j).card : ℝ) := by
    have he : F.card ≤ ∑ j ∈ J, (part j).card := (card_le_card hcover).trans card_biUnion_le
    exact_mod_cast he
  calc
    _ ≤ ∑ j ∈ J, ((part j).card : ℝ) * (Real.log (cut n))^2 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ ∑ j ∈ J, 6000000 * B^2 * (n : ℝ) * (wt j.1.1 / (j.1.2 : ℝ) * wt j.2) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨he,hy⟩ := mem_product.mp hj
      obtain ⟨hx,hk,hk2⟩ := event_info ht he
      exact fibre_bound n B ht hB hs (part j) (fun e h => hF e (mem_filter.mp h).1)
        j.1.1 j.2 j.1.2 hx hy hk hk2
        (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
    _ = _ := by
      unfold J
      rw [← mul_sum, sum_product, sum_mul_sum]

end ER4
