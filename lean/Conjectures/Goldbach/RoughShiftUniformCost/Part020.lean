import Conjectures.Goldbach.RoughShiftUniformCost.Part009
import Conjectures.Goldbach.RoughShiftUniformCost.Part011
import Conjectures.Goldbach.RoughShiftUniformCost.Part019

/-! 在足够大的 N 上，候选平移数能够支付研究台 Sidon 选择要求的四次方门槛。 -/

namespace UniformCostResearch.RoughShift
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
end UniformCostResearch.RoughShift

/-! 组合数值常数与最小配额。把实际可构造的结论与原题还需要的计数界分开。 -/

namespace UniformCostResearch.RoughShift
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
end UniformCostResearch.RoughShift
