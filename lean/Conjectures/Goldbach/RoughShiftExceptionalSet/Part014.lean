import Conjectures.Goldbach.RoughShiftExceptionalSet.Part013

/-! 分段使用两条筛界。尾段只支付两种密度之差，适用于任意区间。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 全部真素数对与粗合数互斥。省去的低端至多有一个筛限那么多项。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Finset Real
noncomputable section

theorem lower_cut_small (ht : 0 < twins) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^alpha ≤ e*scale N := by
  have h := eventually_pow_log (a := 1-alpha) (by norm_num [alpha])
    zero_lt_one (show 0 < e*(2*twins) by positivity) 2
  filter_upwards [h,eventually_ge_atTop 2] with N hN hn
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  rw [sub_sub_cancel,one_mul] at hN
  rw [scale_eq,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hl)]
  linarith only [hN,mul_le_mul_of_nonneg_right (singular_ge ht N)
    (mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) N))]

theorem split_gold (N : ℕ) :
    ((bad N).card:ℝ) + gold N ≤ (reflected N).card + (N:ℝ)^alpha := by
  let S := (range N).filter fun p => p.Prime ∧ (N-p).Prime
  have h : S ⊆ pairSlice N 0 N ∪ Icc 1 (lowCut N) := by
    intro m hm
    obtain ⟨hm,hp,hq⟩ := mem_filter.mp hm
    have hl := mem_range.mp hm
    by_cases hv : m ≤ lowCut N
    · exact mem_union_right _ (mem_Icc.mpr ⟨hp.one_le,hv⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hq⟩,Nat.zero_le _,hl⟩,hp⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le,hl⟩,?_⟩
    intro p hmem
    have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hmem)
      hp).mp (Nat.dvd_of_mem_primeFactors hmem)
    rw [heq]
    exact (Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^alpha) |>.mp (lt_of_not_ge hv)).le
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h₁
  have h₂ := split_slice N 0 N
  have h₃ := card_le_card (filter_subset (fun m => 0 ≤ m ∧ m < N) (reflected N))
  have ha : slice (bad N) 0 N = bad N :=
    filter_eq_self.mpr fun _ hm => ⟨Nat.zero_le _,bad_lt hm⟩
  rw [ha] at h₂
  have hn : (bad N).card + S.card ≤ (reflected N).card + lowCut N := by
    change (slice (reflected N) 0 N).card ≤ _ at h₃
    omega
  have hc := Nat.cast_le (α := ℝ) |>.mpr hn
  rw [Nat.cast_add,Nat.cast_add] at hc
  exact hc.trans (add_le_add_right (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^alpha)) _)

theorem HighLocal.small_of_gold {N : ℕ} (h : HighLocal N)
    (hz : (N:ℝ)^alpha ≤ (1/1000000)*scale N)
    (hg : 97093/100000*scale N ≤ gold N) :
    ((bad N).card:ℝ) ≤ 272157/100000*scale N := by
  have hh := h.mixed_mass (B := reflected N) (Subset.refl _)
  norm_num [localRate,mixError] at hh
  linarith only [split_gold N,hg,hh,hz,h.big]

end
end ExceptionalSetResearch.RoughShift
