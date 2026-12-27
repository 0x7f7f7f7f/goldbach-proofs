import Conjectures.Goldbach.RoughShiftExceptionalSet.Part013

/-! 截尾误差。用总表示数上界乘以删掉的一阶矩，不逐窗支付尾部费用。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

theorem hits_mono {B D : Finset ℕ} (hd : D ⊆ B) (A : Finset ℕ) (j : ℕ) :
    hits D A j ≤ hits B A j := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd hb⟩,h⟩

theorem hits_square_diff {x y n U : ℝ} (hn : 0 ≤ n) (h : y ≤ x) (hx : n*x ≤ U) :
    n*(x^2-y^2) ≤ 2*U*(x-y) := by
  have hu : n*(x+y) ≤ 2*U := by linarith only [hx,mul_le_mul_of_nonneg_left h hn]
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

theorem cost_drop {B D A : Finset ℕ} {N : ℕ} {U : ℝ}
    (hb : ∀ m ∈ B, m < N) (ha : A ⊆ pool N) (hd : D ⊆ B)
    (hu : ∀ j, (N:ℝ)*hits B A j ≤ U) :
    (N:ℝ)*cost B A ≤ (N:ℝ)*cost D A + 2*U*A.card*(B \ D).card := by
  have hp : ∀ a ∈ A, 100*a ≤ N := fun _ hm => mem_pool.mp (ha hm)
  have hm := hit_moments hb hp
  have hm' := hit_moments (B := D) (fun _ hn => hb _ (hd hn)) hp
  have hh : (∑ j ∈ support N, (N:ℝ)*((hits B A j:ℝ)^2-(hits D A j:ℝ)^2)) ≤
      ∑ j ∈ support N, 2*U*((hits B A j:ℝ)-hits D A j) :=
    sum_le_sum fun j _ => hits_square_diff (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (hits_mono hd A j)) (hu j)
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,hm.1,hm.2,hm'.1,hm'.2] at hh
  rw [card_sdiff_of_subset hd,Nat.cast_sub (card_le_card hd)]
  have hg : ((D.card:ℝ)) ≤ B.card := Nat.cast_le.mpr (card_le_card hd)
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) A.card)
  linarith only [hh,mul_le_mul_of_nonneg_left hg hc]

theorem LocalBound.hits_bands {N : ℕ} (h : LocalBound N) {B : Finset ℕ}
    (hb : B ⊆ reflected N) (j : ℕ) :
    (N:ℝ)*hits B (bands N) j ≤ windowConst*(bands N).card*scale N := by
  have hd := (bands_geometry h.large).1
  have h₁ := h.windows hb j
  have h₂ : (N:ℝ)*hits B (rightEnd (width N) (stride N)) j ≤
      windowConst * (width N:ℝ) * scale N := by
    by_cases hj : stride N ≤ j
    · have he : hits B (rightEnd (width N) (stride N)) j =
          hits B (range (width N)) (j-stride N) := by
        simpa only [Nat.sub_add_cancel hj] using hits_right B (width N) (stride N) (j-stride N)
      rw [he,hits_range]
      exact h.windows hb _
    · have hz : hits B (rightEnd (width N) (stride N)) j = 0 := by
        refine hits_zero fun a hae m _ => ?_
        obtain ⟨b,_,rfl⟩ := mem_image.mp hae
        omega
      rw [hz,Nat.cast_zero,mul_zero]
      have hy : 0 ≤ scale N := by linarith only [h.scale_large]
      unfold windowConst
      positivity
  rw [bands,hits_ends _ hd,hits_range,ends_card hd,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [h₁,h₂]

def spill : ℝ := 2*windowConst*tailRate

theorem HighLocal.toll {N : ℕ} (h : HighLocal N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    (N:ℝ)*cost B (bands N) ≤ (N:ℝ)*cost (trim N B) (bands N) +
      spill * (((bands N).card:ℝ)*scale N)^2 := by
  have h₁ : ∀ m ∈ B, m < N := fun _ hm => (rough_range (mem_filter.mp (hb hm)).1).2
  apply (cost_drop h₁ (bands_subset h.large) trim_sub (h.hits_bands hb)).trans
  have hy : 0 ≤ scale N := by linarith only [h.big]
  have hw : 0 ≤ windowConst := by norm_num [windowConst]
  have hp : 0 ≤ 2 * (windowConst * (bands N).card * scale N) * (bands N).card := by positivity
  unfold spill
  linarith only [mul_le_mul_of_nonneg_left (h.tail hb) hp]

end
end ExceptionalSetResearch.RoughShift
