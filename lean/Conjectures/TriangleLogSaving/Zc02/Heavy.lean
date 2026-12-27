import Conjectures.TriangleLogSaving.Zc02.Far

open Finset
open scoped Classical
noncomputable section

namespace ZDensityWindow

private def scaledBoth (H : Finset ℝ) (b : ℝ) : Finset ℝ :=
  H.image (fun x => b*x) ∪ H.image (fun x => -(b*x))

private def orders (H : Finset ℝ) (b y : ℝ) : ℕ :=
  (if y/b ∈ H then mu (y/b) else 0) + (if -(y/b) ∈ H then mu (-(y/b)) else 0)

private theorem total_orders (H : Finset ℝ) {b : ℝ} (hb : 0 < b)
    (hh : ∀ x ∈ H, 0 < x) :
    (∑ y ∈ scaledBoth H b, orders H b y) = 2 * ∑ y ∈ H, mu y := by
  have hd : Disjoint (H.image (fun x => b*x)) (H.image (fun x => -(b*x))) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz, he⟩ := mem_image.mp hy'
    linarith [mul_pos hb (hh x hx), mul_pos hb (hh z hz)]
  have hn (x : ℝ) (hx : x ∈ H) : -x ∉ H := by
    intro h
    linarith [hh x hx, hh (-x) h]
  have hi : Function.Injective (fun x : ℝ => b*x) :=
    fun _ _ h => mul_left_cancel₀ hb.ne' h
  have hi' : Function.Injective (fun x : ℝ => -(b*x)) :=
    fun _ _ h => hi (neg_injective h)
  rw [scaledBoth, sum_union hd, sum_image hi.injOn, sum_image hi'.injOn, two_mul]
  congr 1
  · exact sum_congr rfl fun x hx => by
      simp [orders, mul_div_cancel_left₀ _ hb.ne', hx, hn x hx]
  · exact sum_congr rfl fun x hx => by
      simp [orders, neg_div, mul_div_cancel_left₀ _ hb.ne', hx, hn x hx]

private theorem weaken {H : Finset ℝ} {b : ℝ} (hb : 0 < b) (g : ℝ)
    (hc : Can (b*g) 200 8 (fun y => if y ∈ scaledBoth H b then orders H b y else 0)) :
    Can (b*g) 200 8 (fun y => wanted H g (y/b)) := by
  obtain ⟨ι, inst, a, t, ht, ha, hj, hz⟩ := hc
  refine ⟨ι, inst, a, t, ht, ha, hj, ?_⟩
  intro y j h
  apply hz y j
  apply h.trans_le
  change wanted H g (y/b) ≤ if y ∈ scaledBoth H b then orders H b y else 0
  by_cases hy : y ∈ scaledBoth H b
  · rw [ite_eq_left hy, wanted, orders]
    refine Nat.add_le_add_right ?_ _
    by_cases h' : y/b ∈ H.erase g
    · simp [h', (mem_erase.mp h').2]
    · simp [h']
  · have hp : y/b ∉ H := fun h' => hy (mem_union_left _
      (mem_image.mpr ⟨y/b, h', mul_div_cancel₀ y hb.ne'⟩))
    have hn : -(y/b) ∉ H := fun h' => hy (mem_union_right _
      (mem_image.mpr ⟨-(y/b), h', by rw [mul_neg, neg_neg, mul_div_cancel₀ _ hb.ne']⟩))
    simp [wanted, hy, hp, hn]

theorem erase_heavy (U H : Finset ℝ) (b : ℝ) (hb : 0 < b)
   (he : ∀ g ∈ U, ∀ y ∈ U, g ≠ y → 1 ≤ |b*g-b*y|)
   (hh : ∀ x ∈ H, 0 < x) :
   ∃ G : Finset ℝ, G ⊆ U ∧ (U.card:ℝ) ≤ (G.card:ℝ) + 8 * ∑ y ∈ H, (mu y:ℝ) ∧
     ∀ g ∈ G, Can (b*g) 200 8 (fun y => wanted H g (y/b)) := by
  let E := U.image (fun x => b*x)
  have hs : sep E := by
    intro x hx y hy hne
    obtain ⟨x, hxu, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hyu, rfl⟩ := mem_image.mp hy
    exact he x hxu y hyu (fun h => hne (by rw [h]))
  obtain ⟨F, hF, hc, hw⟩ := exceptional E (scaledBoth H b) hs (orders H b)
  refine ⟨F.image (fun x => x/b), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hF hz)
    rwa [mul_div_cancel_left₀ _ hb.ne']
  · have hi : Function.Injective (fun x : ℝ => b*x) :=
      fun _ _ h => mul_left_cancel₀ hb.ne' h
    have hj : Function.Injective (fun x : ℝ => x/b) := by
      intro x y h
      simpa only [mul_div_cancel₀ _ hb.ne'] using congrArg (fun z => b*z) h
    rw [card_image_of_injective _ hj]
    unfold E at hc
    rw [card_image_of_injective _ hi, total_orders H hb hh, ← mul_assoc,
      show (4 : ℕ) * 2 = 8 by norm_num] at hc
    exact_mod_cast hc
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    apply weaken hb
    rw [mul_div_cancel₀ _ hb.ne']
    exact hw x hx

end ZDensityWindow
