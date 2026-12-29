import Conjectures.TriangleLogSaving.Hd01.Projection
import Mathlib.Data.Finset.Powerset

-- ProjRestrict
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

theorem joint_trim {Ω T : Finset α} (h : T ⊆ Ω) (l : Labels α) (μ : Weights)
    (A : ℝ) (hA : 0 ≤ A) (hμ : ∀ i x, 0 ≤ μ i x)
    (hf : ∀ i x, x ∈ T.image (l i) → (Ω.card : ℝ)*μ i x ≤ 100*freq T l i x)
    (hpair : ∀ i j, i ≠ j → ∀ x y,
      ((Ω.filter (fun e => l i e = x ∧ l j e = y)).card : ℝ) ≤ A*μ i x*μ j y*Ω.card) :
    Joint T l (20000*A/Ω.card) := by
  intro i j hij x y
  let S := T.filter (fun e => l i e = x ∧ l j e = y)
  have hd : 0 ≤ freq T l i x := Nat.cast_nonneg _
  have hd' : 0 ≤ freq T l j y := Nat.cast_nonneg _
  by_cases hs : S.Nonempty
  · obtain ⟨e,he⟩ := hs
    obtain ⟨he',hx,hy⟩ := mem_filter.mp he
    have hΩ : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e,h he'⟩)
    have h1 := hf i x (mem_image.mpr ⟨e,he',hx⟩)
    have h2 := hf j y (mem_image.mpr ⟨e,he',hy⟩)
    have hmul := mul_le_mul h1 h2 (mul_nonneg hΩ.le (hμ j y)) (by positivity)
    have hn : (S.card : ℝ) ≤ A*μ i x*μ j y*Ω.card :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans (hpair i j hij x y)
    refine hn.trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hΩ]
    linarith only [mul_le_mul_of_nonneg_left hmul hA, mul_nonneg (mul_nonneg hA hd) hd']
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    positivity

theorem joint_scale {Ω T : Finset α} (h : T ⊆ Ω) (A : ℝ) (hA : 0 ≤ A) :
    20000*A/(Ω.card : ℝ)*T.card ≤ 20000*A := by
  have hn : (T.card : ℝ) ≤ Ω.card := Nat.cast_le.mpr (card_le_card h)
  refine (mul_le_mul_of_nonneg_left hn (show 0 ≤ 20000*A/(Ω.card : ℝ) by positivity)).trans ?_
  by_cases hΩ : (Ω.card : ℝ) = 0
  · rw [hΩ, mul_zero]
    positivity
  · rw [div_mul_cancel₀ _ hΩ]

theorem sparse_trim {Ω T : Finset α} (h : T ⊆ Ω) (l : Labels α) (μ : Weights)
    (A b : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i x, x ∈ T.image (l i) → (Ω.card : ℝ)*μ i x ≤ 100*freq T l i x)
    (u : α → ℝ) (hb : ∀ e ∈ Ω, u e = 0 ∨ u e = 1)
    (hw : ∀ i x, ∑ e ∈ fibre Ω l i x, u e ≤ 2*A*b^2*μ i x*Ω.card) :
    Sparse T l u (200*A*b^2) := by
  intro i x
  have hd : 0 ≤ freq T l i x := Nat.cast_nonneg _
  by_cases hx : x ∈ T.image (l i)
  · have hsum : (∑ e ∈ fibre T l i x, u e) ≤ ∑ e ∈ fibre Ω l i x, u e :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h)
        (fun e he _ => binary_nonneg (hb e (mem_filter.mp he).1))
    refine (hsum.trans (hw i x)).trans ?_
    have hz : 0 ≤ 2*A*b^2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left (hf i x hx) hz,
      mul_nonneg (mul_nonneg hA (sq_nonneg b)) hd]
  · have hzero : ∑ e ∈ fibre T l i x, u e = 0 := by
      refine sum_eq_zero fun e he => ?_
      obtain ⟨he',he''⟩ := mem_filter.mp he
      exact (hx (mem_image.mpr ⟨e,he',he''⟩)).elim
    rw [hzero]
    positivity

theorem cover_trim {Ω T : Finset α} (h : T ⊆ Ω) (hs : (Ω.card : ℝ) ≤ 2*T.card)
    (F : Finset Label) (W : Tests α) (A b : ℝ) (hA : 0 ≤ A)
    (hd : ∀ e ∈ Ω, ∑ a ∈ F, W a e ≤ 1)
    (hc : (Ω.card:ℝ) - (∑ a ∈ F, ∑ e ∈ Ω, W a e) ≤ A*b^2 * Ω.card) :
    (T.card:ℝ) - (∑ a ∈ F, ∑ e ∈ T, W a e) ≤ 200*A*b^2*T.card := by
  have hsum : ∑ e ∈ T, (1 - ∑ a ∈ F, W a e) ≤ ∑ e ∈ Ω, (1 - ∑ a ∈ F, W a e) :=
    sum_le_sum_of_subset_of_nonneg h (fun e he _ => sub_nonneg.mpr (hd e he))
  rw [sum_sub_distrib, sum_sub_distrib, sum_comm (s := T), sum_comm (s := Ω)] at hsum
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  have hz := mul_nonneg hA (sq_nonneg b)
  linarith only [hsum, hc, mul_le_mul_of_nonneg_left hs hz,
    mul_nonneg hz (Nat.cast_nonneg (α := ℝ) T.card)]

end HD01.Proj
end
end

-- ProjTrim
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

/-- The frequency penalty uses the size and the reference weights of the
original cell throughout minimization. -/
theorem trim [DecidableEq α] (Ω : Finset α) (l : Labels α) (μ : Weights)
    (F : Finset Label) (W : Tests α) (hμ : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i, ∑ x ∈ Ω.image (l i), μ i x ≤ 1)
    (hb : ∀ a ∈ F, ∀ e ∈ Ω, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ Ω, ∑ a ∈ F, W a e ≤ 1) :
    ∃ T ⊆ Ω, (Ω.card : ℝ) ≤ 2*T.card ∧
      (∀ a ∈ F, ∀ e ∈ T, |err T l (W a) e| ≤ 10) ∧
      (∀ i x, x ∈ T.image (l i) → (Ω.card : ℝ)*μ i x ≤ 100*freq T l i x) := by
  obtain ⟨T,hT,hmin⟩ := exists_min_image Ω.powerset
    (objective Ω.card l μ F W) (powerset_nonempty Ω)
  have ht := mem_powerset.mp hT
  have hn := Nat.cast_nonneg (α := ℝ) Ω.card
  refine ⟨T,ht,?_,?_,?_⟩
  · have h := (hmin Ω (mem_powerset_self Ω)).trans (objective_full Ω l μ F W hm hb hd)
    unfold objective at h
    linarith only [h, hn, loss_nonneg T l F W, mul_nonneg hn (penalty_nonneg T l μ hμ)]
  · intro a ha e he
    have h := hmin (T.erase e) (mem_powerset.mpr ((erase_subset _ _).trans ht))
    have he' : ((T.erase e).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one he
    have hp := mul_le_mul_of_nonneg_left (penalty_mono (erase_subset e T) l μ hμ) hn
    unfold objective at h
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    linarith only [h,he',hp,loss_erase T l F W a ha e he]
  · intro i x hx
    let S := T.filter fun e => ¬l i e = x
    have hs : S ⊆ T := filter_subset _ _
    have hx' : x ∉ S.image (l i) := by
      intro h
      obtain ⟨e,he,he'⟩ := mem_image.mp h
      exact (mem_filter.mp he).2 he'
    have h := hmin S (mem_powerset.mpr (hs.trans ht))
    have hp := mul_le_mul_of_nonneg_left (penalty_drop hs l μ hμ i x hx hx') hn
    have hf : freq T l i x + S.card = T.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := T) (fun e => l i e = x)
    unfold objective at h
    linarith only [h,hp,hf,loss_mono hs l F W]

end HD01.Proj
end
end

-- ProjScore
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

/-- A one-sided estimate suffices for a score against nonnegative tests. -/
theorem fit_le (T : Finset α) (l : Labels α) (u : α → ℝ) (τ : ℝ)
    (h : Sparse T l u τ) (hb : ∀ e ∈ T, u e = 0 ∨ u e = 1)
    (e : α) (he : e ∈ T) :
    fit T l u e ≤ 8*τ + 1/4 + rowCost T l e * (2*τ*T.card) := by
  let v := fun f => proj T l e f - means T l e f
  have hsq : (∑ f ∈ T, (u f)^2) ≤ 2*τ*T.card := by
    exact (sum_congr rfl fun f hf => binary_sq (hb f hf)).trans_le (sparse_total T l u τ h)
  have hcs : (dot T v u)^2 ≤ rowCost T l e * (2*τ*T.card) :=
    (sum_mul_sq_le_sq_mul_sq T v u).trans (mul_le_mul_of_nonneg_left hsq (rowCost_nonneg T l e))
  have haux : dot T v u ≤ 1/4 + rowCost T l e * (2*τ*T.card) := by
    linarith only [hcs, sq_nonneg (dot T v u - 1/2)]
  rw [dot_sub] at haux
  change dot T (proj T l e) u ≤ _
  linarith only [haux,sparse_means T l u τ h e he]

theorem local_score (T : Finset α) (l : Labels α) (F : Finset Label) (W : Tests α)
    (τ : ℝ) (ht : 0 ≤ τ)
    (hb : ∀ a ∈ F, ∀ e ∈ T, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ T, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ a ∈ F, Sparse T l (W a) τ)
    (e : α) (he : e ∈ T) :
    (∑ a ∈ F, fit T l (W a) e * W a e) ≤ 8*τ + 1/4 + rowCost T l e * (2*τ*T.card) := by
  let z := 8*τ + 1/4 + rowCost T l e * (2*τ*T.card)
  have hz : 0 ≤ z := by
    have h0 := rowCost_nonneg T l e
    dsimp only [z]
    positivity
  calc
    _ ≤ ∑ a ∈ F, z * W a e := by
      refine sum_le_sum fun a ha => ?_
      exact mul_le_mul_of_nonneg_right (fit_le T l _ τ (hw a ha) (hb a ha) e he)
        (binary_nonneg (hb a ha e he))
    _ = z * (∑ a ∈ F, W a e) := (mul_sum _ _ _).symm
    _ ≤ z := (mul_le_mul_of_nonneg_left (hd e he) hz).trans_eq (mul_one z)

theorem fitted_score (T : Finset α) (l : Labels α) (F : Finset Label) (W : Tests α)
    (c C τ : ℝ) (ht : 0 ≤ τ) (h : Joint T l c) (hc : c*T.card ≤ C)
    (hb : ∀ a ∈ F, ∀ e ∈ T, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ T, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ a ∈ F, Sparse T l (W a) τ) :
    (∑ a ∈ F, ∑ e ∈ T, fit T l (W a) e * W a e) ≤ (8*τ + 1/4 + 24*C*τ)*T.card := by
  rw [sum_comm]
  have hcost : ∑ e ∈ T, rowCost T l e ≤ 12*C := by
    linarith only [totalCost_le T l c h,hc]
  calc
    _ ≤ ∑ e ∈ T, (8*τ + 1/4 + rowCost T l e * (2*τ*T.card)) :=
      sum_le_sum (local_score T l F W τ ht hb hd hw)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
      have hz : 0 ≤ 2*τ*T.card := by positivity
      linarith only [mul_le_mul_of_nonneg_right hcost hz]

theorem loss_identity (T : Finset α) (l : Labels α) (F : Finset Label) (W : Tests α)
    (hb : ∀ a ∈ F, ∀ e ∈ T, W a e = 0 ∨ W a e = 1) :
    loss T l F W = (∑ a ∈ F, ∑ e ∈ T, W a e) -
      ∑ a ∈ F, ∑ e ∈ T, fit T l (W a) e * W a e := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [err_sq, ← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [err, sub_mul, ← sq, binary_sq (hb a ha e he)]

theorem loss_lower (T : Finset α) (l : Labels α) (F : Finset Label) (W : Tests α)
    (c C τ : ℝ) (ht : 0 ≤ τ) (h : Joint T l c) (hc : c*T.card ≤ C)
    (hsmall : (65 + 48*C)*τ ≤ 1/2)
    (hb : ∀ a ∈ F, ∀ e ∈ T, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ T, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ a ∈ F, Sparse T l (W a) τ)
    (hcover : (T.card : ℝ) - (∑ a ∈ F, ∑ e ∈ T, W a e) ≤ τ*T.card) :
    (T.card : ℝ)/2 ≤ loss T l F W := by
  rw [loss_identity T l F W hb]
  have haux : 8*τ + 1/4 + 24*C*τ + τ ≤ 1/2 := by linarith only [ht,hsmall]
  linarith only [fitted_score T l F W c C τ ht h hc hb hd hw, hcover,
    mul_le_mul_of_nonneg_right haux (Nat.cast_nonneg (α := ℝ) T.card)]

end HD01.Proj
end
end

-- ProjCell
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

def response [DecidableEq α] (T : Finset α) (l : Labels α)
    (W : Tests α) (a : Label) (e : α) : ℝ :=
  if e ∈ T then err T l (W a) e / 10 else 0

theorem response_bound [DecidableEq α] (T : Finset α) (l : Labels α) (W : Tests α)
    (a : Label) (hb : ∀ e ∈ T, |err T l (W a) e| ≤ 10) (e : α) :
    |response T l W a e| ≤ 1 := by
  by_cases he : e ∈ T
  · simp only [response, ite_eq_left he, abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 10), div_le_iff₀ (by norm_num : (0 : ℝ) < 10), one_mul]
    exact hb e he
  · simp [response, he]

theorem response_zero [DecidableEq α] {T Ω : Finset α} (h : T ⊆ Ω) (l : Labels α)
    (W : Tests α) (a : Label) (i : Fin 4) (x : Label) :
    ∑ e ∈ fibre Ω l i x, response T l W a e = 0 := by
  calc
    _ = ∑ e ∈ fibre T l i x, response T l W a e := by
      symm
      refine sum_subset (filter_subset_filter _ h) fun e he he' => ?_
      have hn : e ∉ T := fun ht => he' (mem_filter.mpr ⟨ht,(mem_filter.mp he).2⟩)
      simp [response, hn]
    _ = ∑ e ∈ fibre T l i x, err T l (W a) e / 10 := by
      exact sum_congr rfl fun e he => by simp [response, (mem_filter.mp he).1]
    _ = 0 := by rw [← sum_div, err_zero, zero_div]

theorem response_score [DecidableEq α] {T Ω : Finset α} (h : T ⊆ Ω) (l : Labels α)
    (F : Finset Label) (W : Tests α) :
    ∑ a ∈ F, ∑ e ∈ Ω, response T l W a e * W a e = loss T l F W / 10 := by
  rw [loss, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [err_sq, sum_div]
  calc
    _ = ∑ e ∈ T, response T l W a e * W a e := by
      symm
      refine sum_subset h fun e _ hn => ?_
      simp [response, hn]
    _ = _ := by
      exact sum_congr rfl fun e he => by simp only [response, ite_eq_left he, div_mul_eq_mul_div]

theorem cell {α : Type} [DecidableEq α] (Ω : Finset α) (l : Fin 4 → α → ℕ × ℕ)
    (μ : Fin 4 → ℕ × ℕ → ℝ) (F : Finset (ℕ × ℕ)) (W : ℕ × ℕ → α → ℝ)
    (A b : ℝ) (hA : 0 ≤ A)
    (hsmall : (65 + 48 * (20000*A)) * (200*A*b^2) ≤ 1/2)
    (hμ : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i, ∑ x ∈ Ω.image (l i), μ i x ≤ 1)
    (hpair : ∀ i j, i ≠ j → ∀ x y,
      ((Ω.filter (fun e => l i e = x ∧ l j e = y)).card : ℝ) ≤ A * μ i x * μ j y * Ω.card)
    (hb : ∀ a ∈ F, ∀ e ∈ Ω, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ Ω, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ i x, ∀ a ∈ F,
      ∑ e ∈ Ω.filter (fun e => l i e = x), W a e ≤ 2*A*b^2 * μ i x * Ω.card)
    (hc : (Ω.card:ℝ) - (∑ a ∈ F, ∑ e ∈ Ω, W a e) ≤ A*b^2 * Ω.card) :
    ∃ y : ℕ × ℕ → α → ℝ,
      (∀ a ∈ F, ∀ e ∈ Ω, |y a e| ≤ 1) ∧
      (∀ a ∈ F, ∀ i x, ∑ e ∈ Ω.filter (fun e => l i e = x), y a e = 0) ∧
      (Ω.card:ℝ)/40 ≤ ∑ a ∈ F, ∑ e ∈ Ω, y a e * W a e := by
  obtain ⟨T,hT,hs,herr,hf⟩ := trim Ω l μ F W hμ hm hb hd
  have hJ := joint_trim hT l μ A hA hμ hf hpair
  have hS : ∀ a ∈ F, Sparse T l (W a) (200*A*b^2) := by
    intro a ha
    exact sparse_trim hT l μ A b hA hf (W a) (hb a ha) (fun i x => hw i x a ha)
  have hC := cover_trim hT hs F W A b hA hd hc
  have hL := loss_lower T l F W (20000*A/Ω.card) (20000*A) (200*A*b^2)
    (by positivity) hJ (joint_scale hT A hA) hsmall
    (fun a ha e he => hb a ha e (hT he)) (fun e he => hd e (hT he)) hS hC
  refine ⟨response T l W, ?_, ?_, ?_⟩
  · exact fun a ha e _ => response_bound T l W a (herr a ha) e
  · exact fun a _ i x => response_zero hT l W a i x
  · rw [response_score hT l F W]
    linarith only [hs, hL]

end HD01.Proj
end
end
