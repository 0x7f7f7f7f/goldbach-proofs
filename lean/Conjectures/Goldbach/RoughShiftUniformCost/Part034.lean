import Conjectures.Goldbach.RoughShiftUniformCost.Part025
import Conjectures.Goldbach.RoughShiftUniformCost.Part022
import Conjectures.Goldbach.RoughShiftUniformCost.Part033

/-! 分段使用两条筛界。尾段只支付两种密度之差，适用于任意区间。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def mixError : ℝ := 3152/1000000000

theorem HighLocal.mix {N : ℕ} (h : HighLocal N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    UpperOn N B localRate mixError := by
  intro a b
  let U := min b (trimEnd N)
  let V := max a (trimEnd N)
  have hs : slice B a b ⊆ slice (reflected N) a U ∪ slice B V (min b N) := by
    intro m hm
    obtain ⟨hm,ha,hb'⟩ := mem_filter.mp hm
    have ht := (rough_range (mem_filter.mp (hb hm)).1).2
    by_cases hc : m < trimEnd N
    · exact mem_union_left _ (mem_filter.mpr ⟨hb hm,ha,lt_min hb' hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,max_le ha (le_of_not_gt hc),lt_min hb' ht⟩)
  have hh := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _)))
    (Nat.cast_nonneg (α := ℝ) N)
  rw [Nat.cast_add] at hh
  have h₁ := h.raw (a := a) (min_le_right b (trimEnd N))
  have h₂ := h.intervals B hb V (min b N)
  have hw : ((U-a:ℕ):ℝ) + ((min b N-V:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := by
    exact_mod_cast (show U-a+(min b N-V) ≤ b-a by unfold U V; omega)
  have hv : 100000*((min b N-V:ℕ):ℝ) ≤ N := by
    exact_mod_cast (show 100000*(min b N-V) ≤ N by unfold V trimEnd; omega)
  have hx : (localRate*((U-a:ℕ):ℝ)+2*allowance*N) +
      (rawConst*((min b N-V:ℕ):ℝ)+allowance*N) ≤
      localRate*((b-a:ℕ):ℝ)+mixError*N := by
    norm_num [localRate,rawConst,allowance,mixError]
    linarith only [hw,hv,Nat.cast_nonneg (α := ℝ) N]
  have hy : 0 ≤ scale N := by linarith only [h.big]
  change (N:ℝ)*(slice (reflected N) a U).card ≤
    (localRate*((U-a:ℕ):ℝ)+2*allowance*N)*scale N at h₁
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_right hx hy]

theorem HighLocal.mixed_mass {N : ℕ} (h : HighLocal N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    (B.card:ℝ) ≤ (localRate+mixError)*scale N := by
  have he : slice B 0 N = B := filter_eq_self.mpr fun _ hm =>
    ⟨Nat.zero_le _,(rough_range (mem_filter.mp (hb hm)).1).2⟩
  have hg := h.mix hb 0 N
  rw [he,Nat.sub_zero] at hg
  have hn : 0 < N := by have := h.large; omega
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  linarith only [hg]

end
end UniformCostResearch.RoughShift

/-! 把新的局部常数和两端的计数界合并。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter
noncomputable section

structure Raised (N : ℕ) : Prop extends Prepared N where
  localBound : ∀ B ⊆ center N, UpperOn N B raisedLocal allowance

theorem raised : ∀ᶠ N : ℕ in atTop, Even N → Raised N := by
  filter_upwards [prepared,raised_intervals] with N hp hi he
  exact ⟨hp he,hi he⟩

theorem Raised.raw {N a b : ℕ} (h : Raised N) (hb : b ≤ trimEnd N) :
    (N:ℝ) * (slice (reflected N) a b).card ≤
      (raisedLocal * ((b-a:ℕ):ℝ) + 2*allowance*N) * scale N := by
  let E := slice (reflected N) a b \ center N
  have hh : E.card ≤ 100000 := large_divisors
    (fun _ hm => (mem_filter.mp (Finset.mem_sdiff.mp hm).1).1)
    (fun _ hm => ((mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.2).trans_le hb)
    (fun _ hm => (Finset.mem_sdiff.mp hm).2)
  have hi : slice (reflected N) a b ⊆ slice (center N) a b ∪ E := by
    intro m hm
    by_cases hc : m ∈ center N
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,(mem_filter.mp hm).2⟩)
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm,hc⟩)
  have hm : ((slice (reflected N) a b).card:ℝ) ≤ (slice (center N) a b).card + 100000 := by
    exact_mod_cast (card_le_card hi).trans
      ((card_union_le ..).trans (Nat.add_le_add_left hh _))
  have hc : 100000 ≤ allowance*scale N := by
    norm_num [allowance]
    linarith only [h.big]
  have hn := Nat.cast_nonneg (α := ℝ) N
  linarith only [h.localBound _ (Subset.refl _) a b,mul_le_mul_of_nonneg_left hm hn,
    mul_le_mul_of_nonneg_left hc hn]

theorem Raised.trimmed {N : ℕ} (h : Raised N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    UpperOn N (trim N B) raisedLocal trimError := by
  intro a b
  rw [trim_slice]
  have hi : slice B a (min b (trimEnd N)) ⊆ slice (reflected N) a (min b (trimEnd N)) :=
    fun _ hm => mem_filter.mpr ⟨hb (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  have hg := h.raw (a := a) (min_le_right b (trimEnd N))
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi))
    (Nat.cast_nonneg (α := ℝ) N)).trans
  apply hg.trans
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by linarith only [h.big])
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num [raisedLocal])
  · exact mul_le_mul_of_nonneg_right (by norm_num [allowance,trimError]) (Nat.cast_nonneg _)

theorem Raised.trimmed_dense {N : ℕ} (h : Raised N) (hd : DensePairs N) :
    UpperOn N (trim N (bad N)) (raisedLocal-1) trimError := by
  intro a b
  rw [trim_slice]
  have hy : 0 ≤ scale N := by linarith only [h.big]
  have hh := h.raw (a := a) (min_le_right b (trimEnd N))
  rw [← split_slice,Nat.cast_add] at hh
  have hv := hd a (min b (trimEnd N)) ((min_le_right ..).trans (Nat.sub_le ..))
  have ht : ((min b (trimEnd N)-a:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have hp : 2*allowance+edgeLoss ≤ trimError := by
    norm_num [edgeLoss,meshSize,allowance,trimError]
  have hk : 0 ≤ raisedLocal - 1 := by norm_num [raisedLocal]
  linarith only [hv,hh,mul_le_mul_of_nonneg_right hp (mul_nonneg (Nat.cast_nonneg N) hy),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hk hy)]


def raisedMix : ℝ := 3247/1000000000

theorem Raised.mix {N : ℕ} (h : Raised N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    UpperOn N B raisedLocal raisedMix := by
  intro a b
  let U := min b (trimEnd N)
  let V := max a (trimEnd N)
  have hs : slice B a b ⊆ slice (reflected N) a U ∪ slice B V (min b N) := by
    intro m hm
    obtain ⟨hm,ha,hb'⟩ := mem_filter.mp hm
    have ht := (rough_range (mem_filter.mp (hb hm)).1).2
    by_cases hc : m < trimEnd N
    · exact mem_union_left _ (mem_filter.mpr ⟨hb hm,ha,lt_min hb' hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,max_le ha (le_of_not_gt hc),lt_min hb' ht⟩)
  have hh := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _)))
    (Nat.cast_nonneg (α := ℝ) N)
  rw [Nat.cast_add] at hh
  have h₁ := h.raw (a := a) (min_le_right b (trimEnd N))
  have h₂ := h.intervals B hb V (min b N)
  have hw : ((U-a:ℕ):ℝ) + ((min b N-V:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := by
    exact_mod_cast (show U-a+(min b N-V) ≤ b-a by unfold U V; omega)
  have hv : 100000*((min b N-V:ℕ):ℝ) ≤ N := by
    exact_mod_cast (show 100000*(min b N-V) ≤ N by unfold V trimEnd; omega)
  have hx : (raisedLocal*((U-a:ℕ):ℝ)+2*allowance*N) +
      (rawConst*((min b N-V:ℕ):ℝ)+allowance*N) ≤
      raisedLocal*((b-a:ℕ):ℝ)+raisedMix*N := by
    norm_num [raisedLocal,rawConst,allowance,raisedMix]
    linarith only [hw,hv,Nat.cast_nonneg (α := ℝ) N]
  have hy : 0 ≤ scale N := by linarith only [h.big]
  change (N:ℝ)*(slice (reflected N) a U).card ≤
    (raisedLocal*((U-a:ℕ):ℝ)+2*allowance*N)*scale N at h₁
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_right hx hy]

theorem Raised.mixed_mass {N : ℕ} (h : Raised N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    (B.card:ℝ) ≤ (raisedLocal+raisedMix)*scale N := by
  have he : slice B 0 N = B := filter_eq_self.mpr fun _ hm =>
    ⟨Nat.zero_le _,(rough_range (mem_filter.mp (hb hm)).1).2⟩
  have hg := h.mix hb 0 N
  rw [he,Nat.sub_zero] at hg
  have hn : 0 < N := by have := h.large; omega
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  linarith only [hg]

end
end UniformCostResearch.RoughShift

/-! 新上筛的逐偶数平移费用、全体粗合数数量的充分阈值和素数对稠密时的费用。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter
noncomputable section

def raisedCenter : ℝ := 3683001/1000000
def raisedCost : ℝ := 13497675/1000000
def raisedStrong : ℝ := 7163187/1000000
def raisedSufficient : ℝ := 2728595/1000000

theorem Raised.universal {N : ℕ} {B : Finset ℕ}
    (h : Raised N) (hs : SparseSelection) (hb : B ⊆ reflected N) :
    Built N B raisedCost := by
  have hu := h.trimmed hb
  have hr : 0 ≤ raisedLocal := by norm_num [raisedLocal]
  have hR : raisedLocal + 20000*trimError ≤ raisedCenter := by
    norm_num [raisedLocal,trimError,raisedCenter]
  have hh : trim N B ⊆ reflected N := Subset.trans trim_sub hb
  have hm := hu.total (by linarith only [h.big]) hr hR hh (by have := h.large; omega)
  apply h.build hs hb hu hr hR hm
  norm_num [raisedCenter,spill,tailRate,windowConst,raisedCost]

theorem Raised.dense {N : ℕ} (h : Raised N) (hs : SparseSelection) (hd : DensePairs N) :
    Built N (bad N) raisedStrong := by
  have hu := h.trimmed_dense hd
  have hr : 0 ≤ raisedLocal-1 := by norm_num [raisedLocal]
  have hR : raisedLocal-1 + 20000*trimError ≤ raisedCenter-1 := by
    norm_num [raisedLocal,trimError,raisedCenter]
  have hh : trim N (bad N) ⊆ reflected N := Subset.trans trim_sub (bad_subset N)
  have hm := hu.total (by linarith only [h.big]) hr hR hh (by have := h.large; omega)
  apply h.build hs (bad_subset N) hu hr hR hm
  norm_num [raisedCenter,spill,tailRate,windowConst,raisedStrong]

theorem Raised.small {N : ℕ} {B : Finset ℕ} (h : Raised N) (hs : SparseSelection)
    (hb : B ⊆ reflected N) (hm : (B.card:ℝ) ≤ raisedSufficient*scale N) :
    Built N B 10 := by
  have hh : ((trim N B).card:ℝ) ≤ raisedSufficient*scale N :=
    (Nat.cast_le.mpr (card_le_card trim_sub)).trans hm
  refine h.build hs hb (h.trimmed hb) (by norm_num [raisedLocal]) (R := raisedCenter) ?_ hh ?_
  · norm_num [raisedCenter,raisedLocal,trimError]
  · norm_num [raisedSufficient,raisedCenter,spill,tailRate,windowConst]

theorem raised_search :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ B ⊆ reflected N, Built N B (13497675/1000000) := by
  obtain ⟨M,h⟩ := eventually_atTop.mp raised
  refine ⟨max M 4,le_max_right _ _,?_⟩
  intro N hn he B hb
  exact (h N ((le_max_left _ _).trans hn) he).universal priced_sparse hb

theorem raised_sufficient (h : ∀ᶠ N : ℕ in atTop, Even N →
    ((bad N).card:ℝ) ≤ 2728595/1000000 * scale N) : Target := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (raised.and h)
  refine ⟨max M 4,le_max_right _ _,?_⟩
  intro N hn he
  obtain ⟨hp,hm⟩ := hM N ((le_max_left _ _).trans hn)
  exact ((hp he).small priced_sparse (bad_subset N) (hm he)).search le_rfl

end
end UniformCostResearch.RoughShift
