import Conjectures.TriangleLogSaving.Eu06.Common

open Finset Real
open scoped Classical
noncomputable section
namespace EU6.Cost
variable {α β : Type} [DecidableEq β]

def cnt (A : Finset α) : ℝ := A.card
def phi (A : Finset α) : ℝ := cnt A * log (cnt A)
def fiber (A : Finset α) (p : α → β) (b : β) := A.filter fun x => p x = b
def loss (A : Finset α) {β : Type} [DecidableEq β] [Fintype β] (p : α → β) : ℝ :=
  phi A - ∑ i, phi (fiber A p i)
lemma nn (A : Finset α) : 0 ≤ cnt A := by unfold cnt; positivity
lemma pos {A : Finset α} (h : A.Nonempty) : 0 < cnt A :=
  Nat.cast_pos.mpr (card_pos.mpr h)
lemma mono {A B : Finset α} (h : A ⊆ B) : cnt A ≤ cnt B := Nat.cast_le.mpr (card_le_card h)
lemma sum_cnt (A : Finset α) : ∑ _x ∈ A, (1:ℝ) = cnt A := by simp [cnt]
lemma total (A : Finset α) (p : α → β) :
    ∑ i ∈ A.image p, cnt (fiber A p i) = cnt A := by
  simp_rw [← sum_cnt]
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx) _
lemma log_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*(log y-log x) ≤ y-x := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [log_div hy.ne' hx.ne',sub_mul (y/x),div_mul_cancel₀ _ hx.ne',one_mul,mul_comm] at h
lemma log_lwr : (1:ℝ)/2 ≤ log 2 := by
  have h := log_bound (x:=2) (y:=1) (by norm_num) (by norm_num)
  rw [log_one] at h
  linarith
lemma log_high : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
lemma loss_sum [Fintype β] (A : Finset α) (p : α → β) :
    loss A p = ∑ i ∈ A.image p, cnt (fiber A p i)*(log (cnt A)-log (cnt (fiber A p i))) := by
  unfold loss phi
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,total]
  congr 1
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hf : fiber A p i = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    obtain ⟨h,rfl⟩ := mem_filter.mp hx
    exact hi (mem_image_of_mem _ h)
  simp [hf,cnt]
lemma fiber_pos {A : Finset α} {p : α → β} {i : β} (hi : i ∈ A.image p) :
    0 < cnt (fiber A p i) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact pos ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
lemma loss_bound [Fintype β] {A : Finset α} (p : α → β) (q : β → ℝ)
    (hq : ∀ i ∈ A.image p, 0 < q i) (ht : ∑ i ∈ A.image p, q i ≤ 1) :
    loss A p ≤ ∑ i ∈ A.image p, cnt (fiber A p i)*(-log (q i)) := by
  rw [loss_sum]
  have h (i) (hi : i ∈ A.image p) : 0 < cnt A :=
    (fiber_pos hi).trans_le (mono (filter_subset _ _))
  have h1 := sum_le_sum (s:=A.image p) fun i hi =>
    log_bound (fiber_pos hi) (mul_pos (h i hi) (hq i hi))

  suffices aux : (∑ i ∈ A.image p, cnt (fiber A p i)*(log (cnt A)-log (cnt (fiber A p i)))) -
      (∑ i ∈ A.image p, cnt (fiber A p i)*(-log (q i))) ≤ 0 by exact sub_nonpos.mp aux
  refine le_trans (le_of_eq ?_) (h1.trans ?_)
  · rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [log_mul (h i hi).ne' (hq i hi).ne']; ring
  · rw [sum_sub_distrib,← mul_sum,total]
    exact sub_nonpos.mpr (mul_le_of_le_one_right (nn _) ht)
lemma image_loss [Fintype β] {A : Finset α} {p : α → β} {D : ℝ}
    (hd : 0 < D) (hc : cnt (A.image p) ≤ D) : loss A p ≤ cnt A * log D := by
  have h := loss_bound (A:=A) p (fun _ => D⁻¹) (by intros; positivity) (by
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hd,one_mul]
    exact hc)
  simpa only [log_inv,neg_neg,← sum_mul,total] using h

lemma pred_loss (A : Finset α) (p : α → Bool) (b : Bool) :
    loss A p ≤ cnt A/100000000 + 30*cnt (A.filter fun x => p x ≠ b) := by
  let q : Bool → ℝ := fun i => if i=b then 1-(2:ℝ)⁻¹^30 else (2:ℝ)⁻¹^30
  have hq (i) : 0 < q i := by unfold q; split <;> norm_num
  have ht : ∑ i ∈ A.image p, q i ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hq i).le)).trans ?_
    cases b <;> norm_num [q,Fintype.sum_bool]
  have h := loss_bound (A:=A) p q (fun i _ => hq i) ht
  have h0 : -log (1-(2:ℝ)⁻¹^30) ≤ 1/100000000 := by
    have hu := log_le_sub_one_of_pos (show 0 < (1-(2:ℝ)⁻¹^30)⁻¹ by norm_num)
    rw [log_inv] at hu
    exact hu.trans (by norm_num)
  have h1 : -log ((2:ℝ)⁻¹^30) ≤ 30 := by
    rw [log_pow,log_inv]
    push_cast
    linarith [log_high]
  have hh (i : Bool) : cnt (fiber A p i) * -log (q i) ≤
      cnt (fiber A p i) * (1/100000000) + 30 * (if i ≠ b then cnt (fiber A p i) else 0) := by
    have hn := nn (fiber A p i)
    by_cases he : i=b
    · simp only [q,he,ite_true,ne_eq,not_true_eq_false,ite_false,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left h0 (nn _)
    · simp only [q,he,ite_false,ne_eq,not_false_eq_true,ite_true]
      linarith [mul_le_mul_of_nonneg_left h1 hn]
  refine (h.trans (sum_le_sum fun i _ => hh i)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  have heq : ∑ i ∈ A.image p, (if i ≠ b then cnt (fiber A p i) else 0) =
      cnt (A.filter fun x => p x ≠ b) := by
    rw [← sum_cnt, sum_filter, ← sum_fiberwise_of_maps_to
      (show ∀ x ∈ A, p x ∈ A.image p from fun x hx => mem_image_of_mem _ hx)]
    apply sum_congr rfl
    intro i hi
    rw [← sum_cnt (fiber A p i)]
    by_cases hbi : i ≠ b
    · rw [ite_eq_left hbi]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2,ite_eq_left hbi]
    rw [ite_eq_right hbi]
    symm
    exact sum_eq_zero fun x hx => by rw [(mem_filter.mp hx).2,ite_eq_right hbi]
  rw [heq,total]
  linarith

lemma balanced_loss [Fintype β] {A : Finset α} (p : α → β)
    (hp : ∀ i, 3*(fiber A p i).card ≤ 2*A.card) :
    cnt A / 3 ≤ loss A p := by
  rw [loss_sum]
  calc
    _ = ∑ i ∈ A.image p, cnt (fiber A p i) / 3 := by simp_rw [div_eq_mul_inv,← sum_mul,total]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i hi
      have hx := fiber_pos hi
      have hy := hx.trans_le (mono (filter_subset _ _ : fiber A p i ⊆ A))
      have hl := log_bound hy hx
      have hu : 3*cnt (fiber A p i) ≤ 2*cnt A := by unfold cnt; exact_mod_cast hp i
      have ht : 1/3 ≤ log (cnt A) - log (cnt (fiber A p i)) := by
        apply le_of_mul_le_mul_left _ hy
        linarith
      linarith [mul_le_mul_of_nonneg_left ht hx.le]

def heavy (A : Finset α) (p : α → β) (k : ℕ) : Finset β :=
  (A.image p).filter fun i => cnt A ≤ 2^k * cnt (fiber A p i)

lemma heavy_size {A : Finset α} (p : α → β) (k : ℕ) (hA : A.Nonempty) :
    (heavy A p k).card ≤ 2^k := by
  have h := sum_le_sum (s:=heavy A p k) fun i hi => (mem_filter.mp hi).2
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hh := sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _ : heavy A p k ⊆ A.image p) (fun i _ _ => nn (fiber A p i))
  rw [total] at hh
  have hv := le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ 2^k by positivity))) (pos hA)
  exact_mod_cast hv

lemma light_loss [Fintype β] {A : Finset α} (p : α → β) (k : ℕ) :
    k / 2 * cnt (A.filter fun x => p x ∉ heavy A p k) ≤ loss A p := by
  rw [loss_sum, ← sum_cnt, sum_filter, ← sum_fiberwise_of_maps_to
    (show ∀ x ∈ A, p x ∈ A.image p from fun x hx => mem_image_of_mem _ hx), mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hx := fiber_pos hi
  have hy := mono (filter_subset _ _ : fiber A p i ⊆ A)
  have hsum : ∑ x ∈ fiber A p i, (if p x ∉ heavy A p k then (1:ℝ) else 0) =
      if i ∉ heavy A p k then cnt (fiber A p i) else 0 := by
    simp_rw [← sum_cnt]
    by_cases h : i ∉ heavy A p k
    · rw [ite_eq_left h]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2,ite_eq_left h]
    rw [ite_eq_right h]
    exact sum_eq_zero fun x hx => by rw [(mem_filter.mp hx).2,ite_eq_right h]
  unfold fiber at hsum
  rw [hsum]
  split
  · rename_i hn
    have hh : 2^k * cnt (fiber A p i) < cnt A :=
      lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    have hu := log_le_log (by positivity) hh.le
    rw [log_mul (by positivity) hx.ne',log_pow] at hu
    have hv : (k:ℝ)/2 ≤ log (cnt A) - log (cnt (fiber A p i)) := by
      linarith [mul_le_mul_of_nonneg_left log_lwr (Nat.cast_nonneg (α:=ℝ) k)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hv hx.le
  · rw [mul_zero]
    exact mul_nonneg hx.le (sub_nonneg.mpr (log_le_log hx hy))

end EU6.Cost
