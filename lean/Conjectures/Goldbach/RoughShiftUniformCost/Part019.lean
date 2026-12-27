import Conjectures.Goldbach.RoughShiftUniformCost.Part006
import Conjectures.Goldbach.RoughShiftUniformCost.Part011

/-! 对两端与中间分别取整数弦。端点的总表示数只需计两个不相交短区间。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def boundary (N : ℕ) := range (N/100) ∪ Ico N (N+N/100)

theorem boundary_subset (N : ℕ) : boundary N ⊆ support N := by
  intro j hj
  simp only [boundary,support,mem_union,mem_range,mem_Ico] at hj ⊢
  omega

theorem boundary_card (N : ℕ) : (boundary N).card = 2 * (N/100) := by
  have hd : Disjoint (range (N/100)) (Ico N (N+N/100)) := by
    apply disjoint_left.mpr
    intro j hj hm
    have := mem_range.mp hj
    have := mem_Ico.mp hm
    omega
  rw [boundary,card_union_of_disjoint hd,card_range,Nat.card_Ico]
  omega

theorem sum_hits (B A S : Finset ℕ) :
    ∑ j ∈ S, (hits B A j:ℝ) =
      ∑ a ∈ A, ((B.filter fun m => m+a ∈ S).card:ℝ) := by
  simp only [hits,card_filter,sum_product]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl (fun m _ => by simp [sum_ite_eq])

theorem boundary_chords {N : ℕ} {B A : Finset ℕ}
    (hb : ∀ u ∈ B, u < N) (ha : ∀ a ∈ A, 100*a ≤ N) :
    64 * ((A.card:ℝ)*B.card) ≤ cost B A +
      24 * (∑ j ∈ boundary N, (hits B A j:ℝ)) + 1056 * (N:ℝ) - 216 * ((N/100:ℕ):ℝ) := by
  let r (j : ℕ) := (hits B A j:ℝ)
  have hl (j : ℕ) (_ : j ∈ support N) : 64 * r j ≤
      (r j ^ 2 - r j + 1056) + (if j ∈ boundary N then 24*r j - 636 else 0) := by
    unfold r
    split
    · have := hit_chord (hits B A j) 20
      norm_num at this
      linarith
    · have := hit_chord (hits B A j) 32
      norm_num at this
      linarith
  have he : (support N).filter (· ∈ boundary N) = boundary N := by
    ext j
    exact mem_filter.trans (and_iff_right_of_imp (fun h => boundary_subset N h))
  have h := sum_le_sum hl
  rw [← mul_sum,sum_add_distrib,← sum_filter,he,sum_sub_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,boundary_card] at h
  obtain ⟨hm,hq⟩ := hit_moments hb ha
  unfold r at h
  rw [sum_add_distrib,sum_sub_distrib,hq,hm,sum_const,nsmul_eq_mul,support,card_range] at h
  push_cast at h
  linarith only [h]

end
end UniformCostResearch.RoughShift

/-! 把滑动窗口界反过来用于任意可行解。两端合起来，每个平移只覆盖 N/100 的长度。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

theorem LocalBound.edge {N : ℕ} (h : LocalBound N) {B : Finset ℕ} (hb : B ⊆ reflected N)
    {a : ℕ} (ha : 100*a ≤ N) :
    ((B.filter fun m => m+a ∈ boundary N).card:ℝ) ≤
      (rawConst/100+2*allowance) * scale N := by
  have sub : (B.filter fun m => m+a ∈ boundary N) ⊆
      slice B 0 (N/100-a) ∪ slice B (N-a) N := by
    intro m hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    have := rough_range (mem_filter.mp (hb hm)).1
    simp only [boundary,mem_union,mem_range,mem_Ico] at he
    simp only [slice,mem_union,mem_filter,hm,true_and]
    omega
  have hk := (card_le_card sub).trans (card_union_le _ _)
  have hy : 0 ≤ scale N := by linarith only [h.scale_large]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.large; omega)
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk) hn.le
  rw [Nat.cast_add] at hh
  have h₁ := h.intervals B hb 0 (N/100-a)
  have h₂ := h.intervals B hb (N-a) N
  rw [Nat.sub_zero] at h₁
  have hlen : 100 * (((N/100-a:ℕ):ℝ) + ((N-(N-a):ℕ):ℝ)) ≤ N := by
    exact_mod_cast (show 100 * (N/100-a+(N-(N-a))) ≤ N by omega)
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_right hlen
    (mul_nonneg (show 0 ≤ rawConst by norm_num [rawConst]) hy)]

theorem LocalBound.end_mass {N : ℕ} (h : LocalBound N) {B A : Finset ℕ}
    (hb : B ⊆ reflected N) (ha : ∀ a ∈ A, 100*a ≤ N) :
    64 * ((A.card:ℝ)*B.card) ≤ UniformCostResearch.RoughShift.cost B A +
      24 * (rawConst/100+2*allowance) * ((A.card:ℝ)*scale N) + 26346/25*(N:ℝ) + 216 := by
  have hl := boundary_chords (fun _ hm => (rough_range (mem_filter.mp (hb hm)).1).2) ha
  rw [sum_hits] at hl
  have he := sum_le_sum (fun a h' => h.edge hb (ha a h'))
  rw [sum_const,nsmul_eq_mul] at he
  have hc : (N:ℝ) ≤ 100 * ((N/100:ℕ):ℝ) + 100 := by
    exact_mod_cast (show N ≤ 100 * (N/100)+100 by omega)
  linarith only [hl,he,hc]

def cap : ℝ := 32241537/10000000

private theorem boundary_excess (n x t f : ℝ) (hn : 1000000000 ≤ n)
    (hx : 10*n ≤ x) (hu : x ≤ 21/2*n) (ht : cap*x ≤ t) (hf : n*f ≤ 10*x^2)
    (he : 64*t ≤ f + 24 * (rawConst/100+2*allowance) * x + 26346/25*n + 216) :
    False := by
  have hn' : 0 < n := by linarith only [hn]
  have h₁ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left hx hn'.le
  have h₃ := mul_le_mul_of_nonneg_left ht hn'.le
  have h₄ := mul_le_mul_of_nonneg_left he hn'.le
  have h₅ := mul_le_mul_of_nonneg_left hn hn'.le
  unfold rawConst allowance at h₄
  unfold cap at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅,hf,hn']

theorem LocalBound.necessary {N : ℕ} (h : LocalBound N) (hn : 1000000000 ≤ N)
    {B : Finset ℕ} (hb : B ⊆ reflected N) (hs : Search N (scale N) B) :
    (B.card:ℝ) < cap * scale N := by
  have hn' : 0 < N := by omega
  obtain ⟨A,he,ha⟩ := (search_iff_quota hn').mp hs
  have hy := (ha.pos hn').2
  by_contra! hm
  have hcard : (B.card:ℝ) ≤ N := by
    have sub : B ⊆ range N := fun _ hm => mem_range.mpr (rough_range (mem_filter.mp (hb hm)).1).2
    simpa only [card_range] using Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
  have hs' : scale N ≤ (N:ℝ)/2 := by unfold cap at hm; linarith only [hm,hcard,hy]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 10*(N:ℝ)/scale N by positivity)
  rw [← show A.card = ⌈10*(N:ℝ)/scale N⌉₊ from he] at hc
  have hq : (A.card:ℝ)*scale N ≤ 21/2*N := by
    have ht := mul_lt_mul_of_pos_right hc hy
    rw [add_mul,div_mul_cancel₀ _ hy.ne'] at ht
    linarith only [ht,hs']
  apply boundary_excess N ((A.card:ℝ)*scale N) ((A.card:ℝ)*B.card) (UniformCostResearch.RoughShift.cost B A)
    (by exact_mod_cast hn) ha.2.1 hq _ ha.2.2 (h.end_mass hb ha.1)
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) A.card)]

end
end UniformCostResearch.RoughShift
