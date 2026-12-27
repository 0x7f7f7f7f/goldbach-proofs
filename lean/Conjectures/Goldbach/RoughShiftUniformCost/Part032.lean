import Conjectures.Goldbach.RoughShiftUniformCost.Part025
import Conjectures.Goldbach.RoughShiftUniformCost.Part011
import Conjectures.Goldbach.RoughShiftUniformCost.Part020

/-! 在有区间素数对下界的偶数上，直接从反射总量中扣掉素数项。
两端平移的费用保留原来的有序计数。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def pairConst : ℝ := 300765/100000
def savedCost : ℝ := 900118/100000

def Sharp (N : ℕ) : Prop := ∃ A ⊆ bands N, A.card = quota N (scale N) ∧ UniqueDiff A ∧
  Fits N (scale N) (bad N) A ∧
  (N:ℝ) * cost (bad N) A ≤ savedCost * ((A.card:ℝ)*scale N)^2

theorem sharp_search {N : ℕ} (h : Sharp N) : Search N (scale N) (bad N) := by
  obtain ⟨A,_,_,_,ha,_⟩ := h
  exact ⟨A,ha⟩

theorem density_subtract {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) (a b : ℕ) :
    (N:ℝ) * (slice (bad N) a b).card ≤
      ((rawConst-1) * ((b-a:ℕ):ℝ) + (allowance+edgeLoss) * N) * scale N := by
  have he : slice (bad N) a b = slice (bad N) a (min b N) := by
    ext k
    simp only [slice,mem_filter,lt_min_iff]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2,bad_lt h.1⟩,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩
  have hy : 0 ≤ scale N := by linarith only [hl.scale_large]
  have hu := hl.intervals (reflected N) (Subset.refl _) a (min b N)
  rw [← split_slice,Nat.cast_add] at hu
  have h₁ := hd a (min b N) (min_le_right _ _)
  have h₂ : ((min b N-a:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  rw [he]
  linarith only [hu,h₁,mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (by norm_num [rawConst] : 0 ≤ rawConst-1) hy)]

theorem density_window {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) {a b W : ℕ}
    (h₁ : b-a ≤ W) (h₂ : N ≤ 20000*W) :
    (N:ℝ) * (slice (bad N) a b).card ≤ pairConst * (W:ℝ) * scale N := by
  apply (density_subtract hl hd a b).trans
  apply mul_le_mul_of_nonneg_right _ (by linarith only [hl.scale_large] : 0 ≤ scale N)
  have hb : ((b-a:ℕ):ℝ) ≤ W := by exact_mod_cast h₁
  have hw : (N:ℝ) ≤ 20000*W := by exact_mod_cast h₂
  norm_num [rawConst,pairConst,edgeLoss,allowance,meshSize]
  linarith only [hb,hw,Nat.cast_nonneg (α := ℝ) W]

theorem dense_mass {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) :
    ((bad N).card:ℝ) ≤ pairConst * scale N := by
  have he : slice (bad N) 0 N = bad N := filter_eq_self.mpr (fun _ hm =>
    ⟨Nat.zero_le _,bad_lt hm⟩)
  have h := density_window hl hd (a := 0) (b := N) (W := N) (by omega) (by omega)
  rw [he] at h
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := hl.large; omega)
  apply le_of_mul_le_mul_left _ hn
  linarith only [h]

theorem dense_cost {N : ℕ} (hl : LocalBound N) (hd : DensePairs N) :
    (N:ℝ)*cost (bad N) (bands N) ≤ ((bands N).card:ℝ)^2 * (savedCost * scale N ^ 2) := by
  have hy : 0 ≤ scale N := by linarith only [hl.scale_large]
  have hc : 0 ≤ pairConst := by norm_num [pairConst]
  have hw : ∀ j, (N:ℝ) * (window (bad N) (width N) j).card ≤
      pairConst * (width N:ℝ) * scale N := fun j =>
    density_window hl hd (a := j+1-width N) (b := j+1) (by omega) (by unfold width; omega)
  apply (bands_cost hl.large hy hc (fun _ h => bad_lt h) hw).trans
  have h₁ := mul_le_mul_of_nonneg_left (dense_mass hl hd)
    (show 0 ≤ 201/202*pairConst*((bands N).card:ℝ)^2*scale N by positivity)
  have h₂ : 201/202*pairConst*pairConst ≤ savedCost := by norm_num [pairConst,savedCost]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂
    (sq_nonneg (((bands N).card:ℝ)*scale N))]

theorem sharp_of_dense {N : ℕ} (hs : SparseSelection) (hl : LocalBound N) (hd : DensePairs N)
    (hk : 4 * (quota N (scale N))^4 ≤ (bands N).card) : Sharp N := by
  have hn : 0 < N := by have := hl.large; omega
  have hy : 0 < scale N := by linarith only [hl.scale_large]
  obtain ⟨A,ha,he,hq,hp,hw,hc⟩ := sparse_bound hs hn hy (bands_subset hl.large) hk
    (dense_cost hl hd)
  have h : (N:ℝ) * cost (bad N) A ≤ savedCost * ((A.card:ℝ)*scale N)^2 := by
    linarith only [hc]
  exact ⟨A,ha,he,hq,⟨hp,hw,h.trans (mul_le_mul_of_nonneg_right
    (by norm_num [savedCost] : savedCost ≤ 10) (sq_nonneg _))⟩,h⟩

end
end UniformCostResearch.RoughShift
