import Conjectures.Goldbach.RoughShiftExceptionalSet.Part002
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part008
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part004

/-! 两个相隔 d 的等长平移集合。每隔 d 步的有限链至少损失一次重叠。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def lossAt (u v : ℕ → ℝ) (j : ℕ) := max (v j - u j) 0

/-- 即使重数集中在若干条等差链，沿每条链求差也能保留端点损失。 -/
theorem chain_loss {d L : ℕ} {S : Finset ℕ} {u v : ℕ → ℝ}
    (hv : ∀ j, v (j+d) = u j) (hout : ∀ j ∉ S, v j ≤ u j)
    (hz : ∀ j, u (j + L*d) = 0) :
    ∑ j ∈ S, u j ≤ (L:ℝ) * ∑ j ∈ S, lossAt u v j := by
  have step (k : ℕ) (j : ℕ) : u j - u (j + k*d) ≤
      ∑ i ∈ range k, lossAt u v (j + (i+1)*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have last : u (j + k*d) - u (j + (k+1)*d) ≤ lossAt u v (j + (k+1)*d) := by
        unfold lossAt
        rw [Nat.succ_mul,← add_assoc,hv]
        exact le_max_left _ _
      linarith only [ih,last]
  have hp (i : ℕ) : ∑ j ∈ S, lossAt u v (j + (i+1)*d) ≤ ∑ j ∈ S, lossAt u v j := by
    let f (j : ℕ) := j + (i+1)*d
    have hi : Set.InjOn f S := fun _ _ _ _ e => Nat.add_right_cancel e
    change ∑ j ∈ S, lossAt u v (f j) ≤ _
    rw [← sum_image hi]
    calc
      _ = ∑ j ∈ (S.image f).filter (· ∈ S), lossAt u v j := by
        symm
        apply sum_subset (filter_subset _ _)
        intro j hj hnot
        have hj' : j ∉ S := fun h => hnot (mem_filter.mpr ⟨hj,h⟩)
        exact max_eq_right (sub_nonpos.mpr (hout j hj'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => le_max_right _ _)
  have h := sum_le_sum (s := S) (fun j _ => step L j)
  simp only [hz,sub_zero] at h
  refine h.trans ?_
  rw [sum_comm]
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s := range L) (fun i _ => hp i)

theorem loss_square {r s U : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r ≤ U) (hs' : s ≤ U) :
    (r+s)^2 ≤ U * (r + 3*s - 2*max (s-r) 0) := by
  have h₁ := mul_le_mul_of_nonneg_right hr' hr
  have h₂ := mul_le_mul_of_nonneg_right hs' hs
  rcases le_total s r with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hr' hs]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hs' hr]

theorem two_ends_square {d L : ℕ} {S : Finset ℕ} {u v : ℕ → ℝ} {M U : ℝ}
    (hv : ∀ j, v (j+d) = u j) (hout : ∀ j ∉ S, v j ≤ u j)
    (hz : ∀ j, u (j + L*d) = 0) (hm : ∑ j ∈ S, u j = M) (hm' : ∑ j ∈ S, v j = M)
    (hu : 0 ≤ U) (h : ∀ j ∈ S, 0 ≤ u j ∧ u j ≤ U ∧ 0 ≤ v j ∧ v j ≤ U) :
    (L:ℝ) * (∑ j ∈ S, (u j + v j)^2) ≤ (4*(L:ℝ)-2)*U*M := by
  have hl := chain_loss hv hout hz
  rw [hm] at hl
  have sq : ∑ j ∈ S, (u j + v j)^2 ≤ U * (M + 3*M - 2*∑ j ∈ S, lossAt u v j) := by
    have h' (j : ℕ) (hj : j ∈ S) : (u j + v j)^2 ≤
        U * (u j + 3*v j - 2*lossAt u v j) := by
      obtain ⟨a,b,c,e⟩ := h j hj
      exact loss_square a c b e
    simpa only [← mul_sum,sum_sub_distrib,sum_add_distrib,hm,hm'] using sum_le_sum h'
  linarith only [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_left hl hu]

end
end ExceptionalSetResearch.RoughShift

/-! 在允许区间的左右端点各取一段，再估计实际的有序非对角费用。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def rightEnd (g d : ℕ) := (range g).image fun a => a+d

def ends (g d : ℕ) := range g ∪ rightEnd g d

theorem right_card (g d : ℕ) : (rightEnd g d).card = g := by
  rw [rightEnd,card_image_of_injOn,card_range]
  exact fun _ _ _ _ e => Nat.add_right_cancel e

theorem ends_disjoint {g d : ℕ} (hd : g ≤ d) : Disjoint (range g) (rightEnd g d) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨b,_,rfl⟩ := mem_image.mp hb
  have := mem_range.mp ha
  omega

theorem ends_card {g d : ℕ} (hd : g ≤ d) : (ends g d).card = 2*g := by
  rw [ends,card_union_of_disjoint (ends_disjoint hd),right_card,card_range,two_mul]

theorem ends_subset {N g d : ℕ} (h : d+g ≤ N/100+1) : ends g d ⊆ pool N := by
  intro a ha
  apply mem_range.mpr
  rcases mem_union.mp ha with hl|hr
  · have := mem_range.mp hl
    omega
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    have := mem_range.mp hb
    omega

theorem hits_zero {A B : Finset ℕ} {j : ℕ}
    (h : ∀ a ∈ A, ∀ m ∈ B, m+a ≠ j) : hits B A j = 0 := by
  rw [hits,card_eq_zero,filter_eq_empty_iff]
  rintro ⟨a,m⟩ ham
  exact h _ (mem_product.mp ham).1 _ (mem_product.mp ham).2

theorem hits_right (B : Finset ℕ) (g d j : ℕ) :
    hits B (rightEnd g d) (j+d) = hits B (range g) j := by
  simp only [hits,card_filter,sum_product,rightEnd]
  rw [sum_image (show Set.InjOn (fun a => a+d) (range g) from
    fun _ _ _ _ e => Nat.add_right_cancel e)]
  simp only [← add_assoc,add_left_inj]

theorem hits_ends (B : Finset ℕ) {g d : ℕ} (hd : g ≤ d) (j : ℕ) :
    hits B (ends g d) j = hits B (range g) j + hits B (rightEnd g d) j := by
  simp only [hits,card_filter,sum_product,ends,sum_union (ends_disjoint hd)]

/-- 两段平移的二阶矩，保留对角项方便后面截取恰好 k 个点。 -/
theorem ends_energy {B : Finset ℕ} {N g d L : ℕ} {U : ℝ}
    (hb : ∀ m ∈ B, m < N) (hd : g ≤ d) (hs : d+g ≤ N/100+1)
    (hl : N+g ≤ L*d+1) (hu : 0 ≤ U)
    (h : ∀ j, ((window B g j).card:ℝ) ≤ U) :
    (L:ℝ) * (cost B (ends g d) + ((ends g d).card:ℝ) * B.card) ≤
      (4*(L:ℝ)-2)*U*((g:ℝ)*B.card) := by
  have ha : ∀ a ∈ ends g d, 100*a ≤ N := fun _ h' => mem_pool.mp (ends_subset hs h')
  have ha₁ : ∀ a ∈ range g, 100*a ≤ N := fun _ h' => ha _ (mem_union_left _ h')
  have ha₂ : ∀ a ∈ rightEnd g d, 100*a ≤ N := fun _ h' => ha _ (mem_union_right _ h')
  have hm := (hit_moments hb ha₁).1
  have hm' := (hit_moments hb ha₂).1
  rw [right_card] at hm'
  rw [card_range] at hm
  rw [← (hit_moments hb ha).2]
  simp only [hits_ends B hd,Nat.cast_add]
  refine two_ends_square (d := d) ?_ ?_ ?_ hm hm' hu ?_
  · intro j
    exact congrArg Nat.cast (hits_right B g d j)
  · intro j hj
    have ht : N+N/100 ≤ j := le_of_not_gt (mt mem_range.mpr hj)
    have hz : hits B (rightEnd g d) j = 0 := by
      refine hits_zero fun a hae m hme => ?_
      have := ha₂ a hae
      have := hb m hme
      omega
    rw [hz,Nat.cast_zero]
    exact Nat.cast_nonneg _
  · intro j
    have hz : hits B (range g) (j+L*d) = 0 := by
      refine hits_zero fun a hae m hme => ?_
      have := mem_range.mp hae
      have := hb m hme
      omega
    rw [hz,Nat.cast_zero]
  · intro j _
    refine ⟨Nat.cast_nonneg _,by rw [hits_range]; exact h j,Nat.cast_nonneg _,?_⟩
    by_cases hj : d ≤ j
    · have he : hits B (rightEnd g d) j = hits B (range g) (j-d) := by
        simpa only [Nat.sub_add_cancel hj] using hits_right B g d (j-d)
      rw [he,hits_range]
      exact h _
    · have hz : hits B (rightEnd g d) j = 0 := by
        refine hits_zero fun a hae m _ => ?_
        obtain ⟨b,_,rfl⟩ := mem_image.mp hae
        omega
      simpa only [hz,Nat.cast_zero] using hu

end
end ExceptionalSetResearch.RoughShift

/-! 取两段宽约 N/20000 的平移。相邻段的起点距离容许每条链至多 101 项。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def width (N : ℕ) := N/20000+1

def stride (N : ℕ) := N/100-N/20000

def bands (N : ℕ) := ends (width N) (stride N)

theorem bands_geometry {N : ℕ} (hn : 40000 ≤ N) :
    width N ≤ stride N ∧ stride N + width N ≤ N/100+1 ∧
    N + width N ≤ 101*stride N+1 := by
  unfold width stride
  omega

theorem bands_card {N : ℕ} (hn : 40000 ≤ N) : (bands N).card = 2 * width N :=
  ends_card (bands_geometry hn).1

theorem bands_subset {N : ℕ} (hn : 40000 ≤ N) : bands N ⊆ pool N :=
  ends_subset (bands_geometry hn).2.1

theorem bands_enough {N : ℕ} {Y : ℝ} (hn : 40000 ≤ N) (hy : 100000 ≤ Y) :
    10 * (N:ℝ) ≤ ((bands N).card:ℝ) * Y := by
  rw [bands_card hn,Nat.cast_mul,Nat.cast_ofNat]
  have h : (N:ℝ) ≤ 20000 * (width N:ℝ) := by
    exact_mod_cast (show N ≤ 20000 * width N by unfold width; omega)
  linarith only [h,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) (width N))]

theorem bands_cost {N : ℕ} {B : Finset ℕ} {Y C : ℝ} (hn : 40000 ≤ N)
    (hy : 0 ≤ Y) (hc : 0 ≤ C) (hb : ∀ m ∈ B, m < N)
    (hw : ∀ j, (N:ℝ) * (window B (width N) j).card ≤ C * (width N:ℝ) * Y) :
    (N:ℝ) * cost B (bands N) ≤ 201/202*C*((bands N).card:ℝ)^2*Y*B.card := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hd,hs,hl⟩ := bands_geometry hn
  let U := C * (width N:ℝ) * Y / N
  have hu : 0 ≤ U := by unfold U; positivity
  have hwin (j : ℕ) : ((window B (width N) j).card:ℝ) ≤ U := by
    exact (le_div_iff₀' hn').mpr (hw j)
  have en := ends_energy hb hd hs hl hu hwin
  have hx := mul_le_mul_of_nonneg_left en hn'.le
  have he : (N:ℝ)*U = C * (width N:ℝ) * Y := by
    unfold U
    field_simp
  unfold bands
  rw [ends_card hd,Nat.cast_mul,Nat.cast_ofNat]
  rw [ends_card hd,Nat.cast_mul,Nat.cast_ofNat] at hx
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx,congrArg (fun r : ℝ => r * ((width N:ℝ)*B.card)) he,
    show 0 ≤ (N:ℝ) * (width N:ℝ) * B.card by positivity]

theorem fits_of_bands {N : ℕ} {B : Finset ℕ} {Y C : ℝ} (hn : 40000 ≤ N)
    (hy : 100000 ≤ Y) (hc : 0 ≤ C) (hb : ∀ m ∈ B, m < N)
    (hw : ∀ j, (N:ℝ) * (window B (width N) j).card ≤ C * (width N:ℝ) * Y)
    (hm : 201/202*C*B.card ≤ 10*Y) :
    Fits N Y B (bands N) := by
  have hy' : 0 ≤ Y := by linarith
  refine ⟨fun _ h => mem_pool.mp (bands_subset hn h),bands_enough hn hy,?_⟩
  apply (bands_cost hn hy' hc hb hw).trans
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ ((bands N).card:ℝ)^2*Y by positivity)]

end
end ExceptionalSetResearch.RoughShift

/-! 从统一的筛密度估计到每个窗口、两端平移以及原常数的单个计数充分条件。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Finset Real
noncomputable section

def mainTerm (N : ℕ) := rawConst * (1-slack) * singular N / log N

def HasWeights (N : ℕ) : Prop :=
  ∃ w : ℕ → ℝ, Majorant N (level N) w ∧ density (level N) w ≤ mainTerm N

structure LocalBound (N : ℕ) : Prop where
  large : 40000 ≤ N
  scale_large : 100000 ≤ scale N
  intervals : ∀ B ⊆ reflected N, ∀ a b : ℕ, (N:ℝ) * (slice B a b).card ≤
    (rawConst * ((b-a:ℕ):ℝ) + allowance * N) * scale N

theorem main_eq {N : ℕ} (hn : 2 ≤ N) :
    (N:ℝ) * mainTerm N = rawConst * scale N * log (gate N) := by
  have hp : 0 < log N := log_pos (by exact_mod_cast hn)
  rw [mainTerm,scale_eq,gate_log (by omega)]
  field_simp

theorem local_of_weights (ht : 0 < twins) {c : ℝ} (hc : 0 < c)
    (hap : ProgressionInput c) (hw : ∀ᶠ N : ℕ in atTop, HasWeights N) :
    ∀ᶠ N : ℕ in atTop, LocalBound N := by
  filter_upwards [hw,error_small ht hc,scale_large ht 100000 (by norm_num),
    eventually_ge_atTop 40000] with N h he hy hn
  obtain ⟨w,hw',hv⟩ := h
  have hn' : 2 ≤ N := by omega
  have hn₁ : 1 ≤ N := by omega
  have hp : 0 < log N := log_pos (by exact_mod_cast hn')
  have hg : 0 < log (gate N) := by
    rw [gate_log hn₁]
    exact mul_pos (by norm_num [slack]) hp
  have hm : 0 ≤ mainTerm N :=
    div_nonneg (mul_nonneg (by norm_num [rawConst,slack]) (singular_pos ht N).le) hp.le
  refine ⟨hn,hy,?_⟩
  intro B hb a b
  have h' := slice_upper hn₁ (level_le hn₁) (zero_le_one.trans (budget_one hc N))
    (apControl_of_estimate hc hap hn') hw' hb (gate_one hn₁) hm hv a b
  have h'' : ((slice B a b).card:ℝ) * log (gate N) ≤
      ((b-a:ℕ):ℝ) * mainTerm N + allowance * scale N * log (gate N) := by linarith only [h',he]
  apply le_of_mul_le_mul_right _ hg
  linarith only [mul_le_mul_of_nonneg_left h'' (Nat.cast_nonneg (α := ℝ) N),
    congrArg (fun x : ℝ => ((b-a:ℕ):ℝ) * x) (main_eq hn')]

theorem LocalBound.mass {N : ℕ} (h : LocalBound N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    (B.card:ℝ) ≤ windowConst * scale N := by
  have he : slice B 0 N = B := filter_eq_self.mpr (fun m hm =>
    ⟨Nat.zero_le _,(rough_range (mem_filter.mp (hb hm)).1).2⟩)
  have hu := h.intervals B hb 0 N
  rw [he,Nat.sub_zero] at hu
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.large; omega)
  have hy : 0 ≤ scale N := by linarith only [h.scale_large]
  have hc : rawConst + allowance ≤ windowConst := by norm_num [rawConst,allowance,windowConst]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hu,mul_le_mul_of_nonneg_right hc (mul_nonneg hn.le hy)]

theorem LocalBound.windows {N : ℕ} (h : LocalBound N) {B : Finset ℕ}
    (hb : B ⊆ reflected N) (j : ℕ) :
    (N:ℝ) * (window B (width N) j).card ≤ windowConst * (width N:ℝ) * scale N := by
  have hy : 0 ≤ scale N := by linarith only [h.scale_large]
  have hw : (N:ℝ) ≤ 20000 * (width N:ℝ) := by
    exact_mod_cast (show N ≤ 20000 * width N by unfold width; omega)
  have hj : ((j+1-(j+1-width N):ℕ):ℝ) ≤ width N := Nat.cast_le.mpr (by omega)
  apply (h.intervals B hb (j+1-width N) (j+1)).trans
  apply mul_le_mul_of_nonneg_right _ hy
  linarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ rawConst by norm_num [rawConst]),
    mul_le_mul_of_nonneg_left hw allowance_pos.le,
    mul_le_mul_of_nonneg_right window_check (Nat.cast_nonneg (α := ℝ) (width N))]

theorem LocalBound.cost {N : ℕ} (h : LocalBound N) {B : Finset ℕ}
    (hb : B ⊆ reflected N) :
    (N:ℝ) * cost B (bands N) ≤
      (201/202*windowConst)*((bands N).card:ℝ)^2*scale N*B.card :=
  bands_cost h.large (by linarith only [h.scale_large]) (by norm_num [windowConst])
    (fun _ hm => (rough_range (mem_filter.mp (hb hm)).1).2) (h.windows hb)

theorem LocalBound.relaxed {N : ℕ} (h : LocalBound N) {B : Finset ℕ}
    (hb : B ⊆ reflected N) :
    (N:ℝ) * ExceptionalSetResearch.RoughShift.cost B (bands N) ≤
      1598175/100000 * (((bands N).card:ℝ) * scale N)^2 := by
  have hy : 0 ≤ scale N := by linarith only [h.scale_large]
  apply (h.cost hb).trans
  have hc : 201/202*windowConst*windowConst ≤ 1598175/100000 := by norm_num [windowConst]
  have hp : 0 ≤ 201/202*windowConst*((bands N).card:ℝ)^2*scale N := by
    unfold windowConst
    positivity
  linarith only [mul_le_mul_of_nonneg_left (h.mass hb) hp,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (((bands N).card:ℝ) * scale N))]

theorem LocalBound.sufficient {N : ℕ} (h : LocalBound N) {B : Finset ℕ}
    (hb : B ⊆ reflected N) (hm : (B.card:ℝ) ≤ 6269/2500 * scale N) :
    Fits N (scale N) B (bands N) := by
  refine fits_of_bands h.large h.scale_large (by norm_num [windowConst])
    (fun _ hu => (rough_range (mem_filter.mp (hb hu)).1).2) (h.windows hb) ?_
  unfold windowConst
  linarith only [hm,h.scale_large]

end
end ExceptionalSetResearch.RoughShift
