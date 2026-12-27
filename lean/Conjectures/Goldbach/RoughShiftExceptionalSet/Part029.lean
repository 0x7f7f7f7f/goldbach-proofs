import Conjectures.Goldbach.RoughShiftExceptionalSet.Part002
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part009
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part016

/-! 对两端与中间分别取整数弦。端点的总表示数只需计两个不相交短区间。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 把滑动窗口界反过来用于任意可行解。两端合起来，每个平移只覆盖 N/100 的长度。 -/

namespace ExceptionalSetResearch.RoughShift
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
    64 * ((A.card:ℝ)*B.card) ≤ ExceptionalSetResearch.RoughShift.cost B A +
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
  apply boundary_excess N ((A.card:ℝ)*scale N) ((A.card:ℝ)*B.card) (ExceptionalSetResearch.RoughShift.cost B A)
    (by exact_mod_cast hn) ha.2.1 hq _ ha.2.2 (h.end_mass hb ha.1)
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) A.card)]

end
end ExceptionalSetResearch.RoughShift

/-! 组合数值常数与最小配额。把实际可构造的结论与原题还需要的计数界分开。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter
noncomputable section

def SmallMass (N : ℕ) : Prop := ((bad N).card:ℝ) ≤ 6269/2500 * scale N

def Witness (N : ℕ) (B A : Finset ℕ) : Prop :=
  A ⊆ bands N ∧ A.card = quota N (scale N) ∧ UniqueDiff A ∧
    (∀ a ∈ A, 100*a ≤ N) ∧ 10 * (N:ℝ) ≤ (A.card:ℝ) * scale N ∧
    (N:ℝ) * cost B A ≤ 201/202*windowConst*(A.card:ℝ)^2 * scale N * B.card

theorem LocalBound.select {N : ℕ} (h : LocalBound N) (hs : SparseSelection)
    (hk : 4 * (quota N (scale N))^4 ≤ (bands N).card)
    {B : Finset ℕ} (hb : B ⊆ reflected N) : ∃ A : Finset ℕ, Witness N B A := by
  have hn : 0 < N := by have := h.large; omega
  have hy : 0 < scale N := by linarith only [h.scale_large]
  obtain ⟨A,ha,he,hd,hp,hw,hc⟩ := sparse_bound (B := B)
    (X := 201/202*windowConst*scale N*B.card) hs hn hy (bands_subset h.large) hk
    (by linarith only [h.cost hb])
  exact ⟨A,ha,he,hd,hp,hw,by linarith only [hc]⟩

theorem Witness.relaxed {N : ℕ} {A B : Finset ℕ} (h : Witness N B A)
    (hl : LocalBound N) (hb : B ⊆ reflected N) :
    (N:ℝ) * cost B A ≤ 1598175/100000 * ((A.card:ℝ)*scale N)^2 := by
  have hy : 0 ≤ scale N := by linarith only [hl.scale_large]
  apply h.2.2.2.2.2.trans
  have hc : 201/202*windowConst*windowConst ≤ 1598175/100000 := by norm_num [windowConst]
  have hp : 0 ≤ 201/202*windowConst*(A.card:ℝ)^2*scale N := by
    unfold windowConst
    positivity
  linarith only [mul_le_mul_of_nonneg_left (hl.mass hb) hp,
    mul_le_mul_of_nonneg_right hc (sq_nonneg ((A.card:ℝ) * scale N))]

theorem Witness.fits {N : ℕ} {A : Finset ℕ} (h : Witness N (bad N) A) (hm : SmallMass N) :
    Fits N (scale N) (bad N) A := by
  obtain ⟨_,_,_,hp,hw,hc⟩ := h
  refine ⟨hp,hw,hc.trans ?_⟩
  unfold SmallMass at hm
  have hy : 0 ≤ scale N := by linarith only [hm,Nat.cast_nonneg (α := ℝ) (bad N).card]
  have ht : 201/202*windowConst*(bad N).card ≤ 10 * scale N := by
    unfold windowConst
    linarith only [hm,hy]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (A.card:ℝ)^2 * scale N by positivity)]

theorem target_of_small (hl : ∀ᶠ N : ℕ in atTop, LocalBound N)
    (hm : ∀ᶠ N : ℕ in atTop, Even N → SmallMass N) : Target := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.and hm)
  refine ⟨max M 4,le_max_right _ _,?_⟩
  intro N hn he
  obtain ⟨h,hs⟩ := hM N ((le_max_left _ _).trans hn)
  exact ⟨bands N,h.sufficient (bad_subset N) (hs he)⟩

theorem necessary_of_target (hl : ∀ᶠ N : ℕ in atTop, LocalBound N) (hs : Target) :
    ∀ᶠ N : ℕ in atTop, Even N → ((bad N).card:ℝ) < cap * scale N := by
  obtain ⟨M,_,hM⟩ := hs
  filter_upwards [hl,eventually_ge_atTop M,eventually_ge_atTop 1000000000] with N h hm hn
  exact fun he => h.necessary hn (bad_subset N) (hM N hm he)

end
end ExceptionalSetResearch.RoughShift
