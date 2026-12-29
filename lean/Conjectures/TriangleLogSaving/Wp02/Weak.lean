import Conjectures.TriangleLogSaving.Wp02.Step
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

theorem Dnn {L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) : 0 ≤ D L t := by unfold D; positivity

theorem Wk.enlarge {L A B : ℝ} {s : Finset ℕ} {f : ℕ → ℝ}
    (h : Wk L s f A) (hL : 0 ≤ L) (hb : A ≤ B) : Wk L s f B := by
  intro t ht
  exact (h t ht).trans (mul_le_mul_of_nonneg_right hb (Dnn hL ht))

theorem Wk.sub {L A : ℝ} {s s' : Finset ℕ} {f g : ℕ → ℝ}
    (h : Wk L s f A) (hs : s' ⊆ s) (hg : ∀ j ∈ s', g j ≤ f j) : Wk L s' g A := by
  intro t ht
  apply le_trans _ (h t ht)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨he,hh⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hs he,hh.trans_le (hg j he)⟩

theorem Wk.mono {L A : ℝ} {s : Finset ℕ} {f g : ℕ → ℝ}
    (h : Wk L s f A) (hg : ∀ j ∈ s, g j ≤ f j) : Wk L s g A :=
  h.sub (fun _ hj => hj) hg

theorem Wk.restrict {L A : ℝ} {s s' : Finset ℕ} {f : ℕ → ℝ}
    (h : Wk L s f A) (hs : s' ⊆ s) : Wk L s' f A := h.sub hs fun _ _ => le_rfl

theorem Dscale {L t b : ℝ} (hl : 0 ≤ L) (ht : 0 < t) (hb : 1 ≤ b) :
    D L (t / b) ≤ b^2 * D L t := by
  have hb' : 0 < b := by linarith
  have he : √b ≤ b^2 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (b-1)]⟩ : √b ≤ b).trans
      (by nlinarith)
  unfold D
  rw [Real.sqrt_div ht.le,div_pow,div_div_eq_mul_div,div_div_eq_mul_div, mul_add]
  apply add_le_add
  · exact le_of_eq (by ring)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left he hl]) (by positivity)

theorem Wk.scale {L A : ℝ} {s : Finset ℕ} {f : ℕ → ℝ}
    (h : Wk L s f A) (hL : 0 ≤ L) (ha : 0 ≤ A) {b : ℝ} (hb : 1 ≤ b) :
    Wk L s (fun j => b * f j) (b^2*A) := by
  intro t ht
  have hb' : 0 < b := by linarith
  have hh := h (t/b) (by positivity)
  have he : count s (fun j => b * f j) t = count s f (t/b) := by
    unfold count
    congr 2
    ext j
    simp only [Finset.mem_filter, div_lt_iff₀ hb',mul_comm b]
  rw [he]
  exact (hh.trans (mul_le_mul_of_nonneg_left (Dscale hL ht hb) ha)).trans_eq (by ring)

theorem Wk.add {L A B : ℝ} {s : Finset ℕ} {f g : ℕ → ℝ}
    (h : Wk L s f A) (k : Wk L s g B) (hL : 0 ≤ L) (hab : 0 ≤ A+B) :
    Wk L s (fun j => f j + g j) (4*(A+B)) := by
  intro t ht
  have hi : s.filter (fun j => t < f j + g j) ⊆
      s.filter (fun j => t/2 < f j) ∪ s.filter (fun j => t/2 < g j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union] at *
    rcases lt_or_ge (t/2) (f j) with hh|hh
    · exact Or.inl ⟨hj.1,hh⟩
    · exact Or.inr ⟨hj.1, by linarith [hj.2]⟩
  have he := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  have hs : count s (fun j => f j + g j) t ≤ count s f (t/2) + count s g (t/2) := by
    unfold count
    exact_mod_cast he
  refine (hs.trans (add_le_add (h _ (by positivity)) (k _ (by positivity)))).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (Dscale hL ht (by norm_num : (1:ℝ) ≤ 2)) hab).trans_eq (by ring)

end WLo
