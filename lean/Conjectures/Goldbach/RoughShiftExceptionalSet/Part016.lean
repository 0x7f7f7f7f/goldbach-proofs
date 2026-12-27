import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part009
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part015

/-! 在足够大的 N 上，候选平移数能够支付研究台 Sidon 选择要求的四次方门槛。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Real Finset
noncomputable section

def UniqueDiff (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d →
    b-a = d-c → a = c ∧ b = d

def SparseSelection : Prop :=
  ∀ (P B : Finset ℕ) (k : ℕ), 0 < k → 4 * k^4 ≤ P.card →
    ∃ A ⊆ P, A.card = k ∧ UniqueDiff A ∧
      (P.card:ℝ)^2 * cost B A ≤ (k:ℝ)^2 * cost B P

theorem quota_log {N : ℕ} (ht : 0 < twins) (hn : 2 ≤ N) (hl : 1 ≤ log N) :
    (quota N (scale N):ℝ) ≤ (5/twins + 1)*log N^2 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl' := sq_pos_of_pos (zero_lt_one.trans_le hl)
  have hy : 0 < scale N := by
    rw [scale_eq]
    exact div_pos (mul_pos (singular_pos ht N) hn') hl'
  have h₁ : 10*(N:ℝ)/scale N ≤ 5/twins * log N^2 := by
    rw [div_le_iff₀ hy,scale_eq]
    have he : 5/twins * log N^2 * (singular N * N / log N^2) =
        5 * singular N * N / twins := by field_simp
    rw [he,le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right (singular_ge ht N) hn'.le]
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 10*(N:ℝ)/scale N by positivity)
  unfold quota
  linarith only [h₁,h₂,one_le_pow₀ hl (n := 2)]

theorem ample (ht : 0 < twins) :
    ∀ᶠ N : ℕ in atTop, 4 * (quota N (scale N))^4 ≤ (bands N).card := by
  have he := eventually_pow_log (a := 1) zero_lt_one
    (show 0 < 40000*(5/twins+1)^4 by positivity) zero_lt_one 8
  filter_upwards [he,large_log,eventually_ge_atTop 40000] with N h hl hn
  simp only [sub_self,rpow_zero,mul_one,one_mul] at h
  have hq := pow_le_pow_left₀ (Nat.cast_nonneg _) (quota_log ht (by omega) hl) 4
  have hx : (40000:ℝ) * (quota N (scale N):ℝ)^4 ≤ N := by linarith only [h,hq]
  have hk : 40000 * (quota N (scale N))^4 ≤ N := by exact_mod_cast hx
  rw [bands_card hn,width]
  omega

/-- 先取得低费用的池，再保留准确的平移数。此处允许任意归一化上界。 -/
theorem sparse_bound {N : ℕ} {Y X : ℝ} {B P : Finset ℕ}
    (hs : SparseSelection) (hn : 0 < N) (hy : 0 < Y) (hp : P ⊆ pool N)
    (hk : 4 * (quota N Y)^4 ≤ P.card) (hc : (N:ℝ) * cost B P ≤ (P.card:ℝ)^2 * X) :
    ∃ A ⊆ P, A.card = quota N Y ∧ UniqueDiff A ∧ (∀ a ∈ A, 100*a ≤ N) ∧
      10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧ (N:ℝ) * cost B A ≤ (A.card:ℝ)^2 * X := by
  have hq := quota_pos hn hy
  have hpp : 0 < P.card := lt_of_lt_of_le (by positivity) hk
  obtain ⟨A,ha,he,hd,hcost⟩ := hs P B _ hq hk
  refine ⟨A,ha,he,hd,fun _ h => mem_pool.mp (hp (ha h)),(quota_le hy).mp he.ge,?_⟩
  rw [he]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hpp))
  linarith only [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hc (sq_nonneg (quota N Y:ℝ))]

end
end ExceptionalSetResearch.RoughShift

/-! 两段平移的费用界。三个系数分别对应全体偶数、已有真素数对下界的偶数、只给出总量的情形。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift
