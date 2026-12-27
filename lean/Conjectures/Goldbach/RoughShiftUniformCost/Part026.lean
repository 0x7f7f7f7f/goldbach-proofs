import Conjectures.Goldbach.RoughShiftUniformCost.Part025
import Conjectures.Goldbach.RoughShiftUniformCost.Part020

/-! 截尾误差。用总表示数上界乘以删掉的一阶矩，不逐窗支付尾部费用。 -/

namespace UniformCostResearch.RoughShift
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
end UniformCostResearch.RoughShift

/-! 两段平移的费用界。三个系数分别对应全体偶数、已有真素数对下界的偶数、只给出总量的情形。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def centerRate : ℝ := 36925 / 10000
def highCost : ℝ := 1356739 / 100000
def strongCost : ℝ := 7214 / 1000
def sufficientRate : ℝ := 272157 / 100000

def Built (N : ℕ) (B : Finset ℕ) (C : ℝ) : Prop :=
  ∃ A ⊆ bands N, A.card = quota N (scale N) ∧ UniqueDiff A ∧
    (∀ a ∈ A, 100*a ≤ N) ∧ 10 * (N:ℝ) ≤ (A.card:ℝ)*scale N ∧
      (N:ℝ)*cost B A ≤ C*((A.card:ℝ)*scale N)^2

theorem Built.search {N : ℕ} {B : Finset ℕ} {C : ℝ} (h : Built N B C) (hc : C ≤ 10) :
    Search N (scale N) B := by
  obtain ⟨A,_,_,_,ha,hk,hh⟩ := h
  exact ⟨A,ha,hk,hh.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem UpperOn.band {N a b W : ℕ} {D : Finset ℕ} {r R : ℝ}
    (h : UpperOn N D r trimError) (hy : 0 ≤ scale N) (hr : 0 ≤ r)
    (hR : r+20000*trimError ≤ R) (ha : b-a ≤ W) (hw : N ≤ 20000*W) :
    (N:ℝ)*(slice D a b).card ≤ R*(W:ℝ)*scale N := by
  apply (h _ _).trans
  apply mul_le_mul_of_nonneg_right _ hy
  have h₁ : (N:ℝ) ≤ 20000*W := by exact_mod_cast hw
  have h₂ : ((b-a:ℕ):ℝ) ≤ W := Nat.cast_le.mpr ha
  have hp : 0 ≤ trimError := by norm_num [trimError]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hr,
    mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) W)]

theorem UpperOn.total {N : ℕ} {D : Finset ℕ} {r R : ℝ}
    (h : UpperOn N D r trimError) (hy : 0 ≤ scale N) (hr : 0 ≤ r)
    (hR : r+20000*trimError ≤ R) (hd : D ⊆ reflected N) (hn : 0 < N) :
    (D.card:ℝ) ≤ R*scale N := by
  have he : slice D 0 N = D := filter_eq_self.mpr fun _ hm =>
    ⟨Nat.zero_le _,(rough_range (mem_filter.mp (hd hm)).1).2⟩
  have hg := h.band hy hr hR (a := 0) (b := N) (W := N) (by omega) (by omega)
  rw [he] at hg
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  linarith only [hg]

structure Prepared (N : ℕ) : Prop extends HighLocal N where
  enough : 4 * (quota N (scale N))^4 ≤ (bands N).card

theorem Prepared.build {N : ℕ} {B : Finset ℕ} {r R M C : ℝ}
    (h : Prepared N) (hs : SparseSelection) (hb : B ⊆ reflected N)
    (hu : UpperOn N (trim N B) r trimError) (hr : 0 ≤ r)
    (hR : r+20000*trimError ≤ R) (hm : ((trim N B).card:ℝ) ≤ M*scale N)
    (hc : 201/202*R*M+spill ≤ C) : Built N B C := by
  have hy : 0 < scale N := by linarith only [h.big]
  have hn : 0 < N := by have := h.large; omega
  have hp : 0 ≤ R := by
    have : 0 ≤ trimError := by norm_num [trimError]
    linarith only [this,hR,hr]
  have hd : ∀ m ∈ trim N B, m < N :=
    fun _ hm => (rough_range (mem_filter.mp (hb (trim_sub hm))).1).2
  have hw : ∀ j, (N:ℝ) * (window (trim N B) (width N) j).card ≤ R*(width N:ℝ)*scale N :=
    fun j => hu.band hy.le hr hR (a := j+1-width N) (b := j+1) (by omega) (by unfold width; omega)
  have h₁ := bands_cost h.large hy.le hp hd hw
  have h₂ := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 201/202*R*((bands N).card:ℝ)^2*scale N by positivity)
  have hh : (N:ℝ)*cost B (bands N) ≤ ((bands N).card:ℝ)^2 * (C*(scale N)^2) := by
    linarith only [h.toll hb,h₁,h₂,mul_le_mul_of_nonneg_right hc
      (sq_nonneg (((bands N).card:ℝ)*scale N))]
  obtain ⟨A,ha,he,hq,hp,hw,hc⟩ := sparse_bound hs hn hy (bands_subset h.large) h.enough hh
  exact ⟨A,ha,he,hq,hp,hw,by linarith only [hc]⟩

theorem Prepared.universal {N : ℕ} {B : Finset ℕ}
    (h : Prepared N) (hs : SparseSelection) (hb : B ⊆ reflected N) :
    Built N B highCost := by
  have hu := h.trimmed hb
  have hr : 0 ≤ localRate := by norm_num [localRate]
  have hR : localRate + 20000*trimError ≤ centerRate := by
    norm_num [localRate,trimError,centerRate]
  have hh : trim N B ⊆ reflected N := Subset.trans trim_sub hb
  have hm := hu.total (by linarith only [h.big]) hr hR hh (by have := h.large; omega)
  apply h.build hs hb hu hr hR hm
  norm_num [centerRate,spill,tailRate,windowConst,highCost]

theorem Prepared.dense {N : ℕ} (h : Prepared N) (hs : SparseSelection) (hd : DensePairs N) :
    Built N (bad N) strongCost := by
  have hu := h.trimmed_dense hd
  have hr : 0 ≤ localRate-1 := by norm_num [localRate]
  have hR : localRate-1 + 20000*trimError ≤ centerRate-1 := by
    norm_num [localRate,trimError,centerRate]
  have hh : trim N (bad N) ⊆ reflected N := Subset.trans trim_sub (bad_subset N)
  have hm := hu.total (by linarith only [h.big]) hr hR hh (by have := h.large; omega)
  apply h.build hs (bad_subset N) hu hr hR hm
  norm_num [centerRate,spill,tailRate,windowConst,strongCost]

theorem Prepared.small {N : ℕ} {B : Finset ℕ} (h : Prepared N) (hs : SparseSelection)
    (hb : B ⊆ reflected N) (hm : (B.card:ℝ) ≤ sufficientRate*scale N) :
    Built N B 10 := by
  have hh : ((trim N B).card:ℝ) ≤ sufficientRate*scale N :=
    (Nat.cast_le.mpr (card_le_card trim_sub)).trans hm
  refine h.build hs hb (h.trimmed hb) (by norm_num [localRate]) (R := centerRate) ?_ hh ?_
  · norm_num [centerRate,localRate,trimError]
  · norm_num [sufficientRate,centerRate,spill,tailRate,windowConst]

end
end UniformCostResearch.RoughShift
