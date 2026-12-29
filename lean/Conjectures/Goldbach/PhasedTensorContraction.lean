import Mathlib

theorem Conjectures.Goldbach.PhasedTensorContraction : (by
  classical
  exact (∀ (α β γ : Type) (s : Finset α) (t : Finset β) (u : Finset γ)
    (c : α → ℝ) (e : β → ℝ) (a : α × β → γ → ℝ) (z : γ → ℝ) (D : ℝ),
    0 ≤ D → (∑ i ∈ s, |c i|) ≤ 1 → (∑ j ∈ t, |e j|) ≤ 1 →
    (∀ p ∈ s ×ˢ t, |∑ k ∈ u, a p k*z k| ≤ D) →
    |∑ k ∈ u, (∑ p ∈ s ×ˢ t, (c p.1*e p.2)*a p k)*z k| ≤ D) ∧
    ((∀ (α β : Type) (s : Finset α) (t : Finset β)
    (x y : α → ℂ) (a c : α → β → ℂ) (w : β → ℝ),
    (∀ i ∈ s, x i-y i = ∑ j ∈ t, c i j*a i j) →
    (∀ i ∈ s, ∀ j ∈ t, ‖c i j‖ ≤ w j) →
    ‖(∑ i ∈ s, x i)-(∑ i ∈ s, y i)‖ ≤ ∑ j ∈ t, w j * ∑ i ∈ s, ‖a i j‖) ∧
    ((∀ (α β : Type) (s : Finset α) (t : Finset β) (K : α → β → ℂ)
    (w : α → ℂ) (z : β → ℂ) (C : ℝ),
    let bound := fun A : α → β → ℂ => ∀ (x : α → ℂ) (y : β → ℂ),
      (∑ i ∈ s, ‖x i‖^2) ≤ 1 → (∑ j ∈ t, ‖y j‖^2) ≤ 1 →
      ‖∑ i ∈ s, ∑ j ∈ t, x i * A i j * y j‖ ≤ C
    (∀ i ∈ s, ‖w i‖ ≤ 1) → (∀ j ∈ t, ‖z j‖ ≤ 1) →
    bound K → bound (fun i j => star (w i)*K i j*z j)) ∧
    (∀ (I J α β γ : Type) (s : Finset I) (t : Finset J)
    (a : I → ℝ) (b : J → ℝ) (u : Finset α) (v : Finset β) (m : Finset γ)
    (K : I × J → α → β → ℂ) (C : ℝ),
    let P := s ×ˢ t
    let B := fun (F : α → β → ℂ) (x : α → ℂ) (y : β → ℂ) =>
      ∑ i ∈ u, ∑ j ∈ v, x i * F i j * y j
    let unit := fun (X : Type) (U : Finset X) (x : X → ℂ) => (∑ i ∈ U, ‖x i‖^2) ≤ 1
    0 ≤ C → (∑ i ∈ s, |a i|) ≤ 1 → (∑ j ∈ t, |b j|) ≤ 1 →
    (∀ p ∈ P, ∀ x y, unit α u x → unit β v y → ‖B (K p) x y‖ ≤ C) →
    ∀ (w : I × J → α → ℂ) (z : I × J → β → ℂ) (x : α → ℂ) (y : β → ℂ),
    (∀ p ∈ P, ∀ i ∈ u, ‖w p i‖ ≤ 1) → (∀ p ∈ P, ∀ j ∈ v, ‖z p j‖ ≤ 1) →
    unit α u x → unit β v y →
    let R := fun p => B (fun i j => star (w p i)*K p i j*z p j) x y
    let Y := fun p => ((a p.1*b p.2:ℝ):ℂ)*R p
    (∀ p ∈ P, ‖R p‖ ≤ C) ∧ ‖∑ p ∈ P, Y p‖ ≤ C ∧
    ∀ (D : I × J → ℂ) (c f : I × J → γ → ℂ) (r : γ → ℝ),
      (∀ p ∈ P, D p - Y p = ∑ k ∈ m, c p k*f p k) →
      (∀ p ∈ P, ∀ k ∈ m, ‖c p k‖ ≤ r k) →
      ‖∑ p ∈ P, D p‖ ≤ C + ∑ k ∈ m, r k * ∑ p ∈ P, ‖f p k‖)))) := by
  classical
  have mix {α β : Type} (s : Finset α) (t : Finset β) (c : α → ℝ) (e : β → ℝ)
      (D : ℝ) (hD : 0 ≤ D) (hc : (∑ i ∈ s, |c i|) ≤ 1)
      (he : (∑ j ∈ t, |e j|) ≤ 1) :
      (∑ p ∈ s ×ˢ t, |c p.1 * e p.2| * D) ≤ D := by
    have hn : 0 ≤ ∑ i ∈ s, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hl : (∑ i ∈ s, |c i|) * (∑ j ∈ t, |e j|) ≤ 1 := by
      calc
        _ ≤ (∑ i ∈ s, |c i|) * 1 := mul_le_mul_of_nonneg_left he hn
        _ ≤ 1 := by simpa using hc
    rw [← Finset.sum_mul]
    have ht : (∑ p ∈ s ×ˢ t, |c p.1 * e p.2|) ≤ 1 := by
      rw [Finset.sum_product]
      simpa only [abs_mul, Finset.sum_mul_sum] using hl
    exact (mul_le_mul_of_nonneg_right ht hD).trans (le_of_eq (one_mul D))
  have err (α β : Type) (s : Finset α) (t : Finset β)
      (x y : α → ℂ) (a c : α → β → ℂ) (w : β → ℝ)
      (h : ∀ i ∈ s, x i-y i = ∑ j ∈ t, c i j*a i j)
      (hc : ∀ i ∈ s, ∀ j ∈ t, ‖c i j‖ ≤ w j) :
      ‖(∑ i ∈ s, x i)-(∑ i ∈ s, y i)‖ ≤ ∑ j ∈ t, w j * ∑ i ∈ s, ‖a i j‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h, Finset.sum_comm]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i hi j hj) (norm_nonneg _)
  have contract (α β : Type) (s : Finset α) (t : Finset β) (K : α → β → ℂ)
      (w : α → ℂ) (z : β → ℂ) (C : ℝ) :
      let bound := fun A : α → β → ℂ => ∀ (x : α → ℂ) (y : β → ℂ),
        (∑ i ∈ s, ‖x i‖^2) ≤ 1 → (∑ j ∈ t, ‖y j‖^2) ≤ 1 →
        ‖∑ i ∈ s, ∑ j ∈ t, x i * A i j * y j‖ ≤ C
      (∀ i ∈ s, ‖w i‖ ≤ 1) → (∀ j ∈ t, ‖z j‖ ≤ 1) →
      bound K → bound (fun i j => star (w i)*K i j*z j) := by
    intro bound hw hz hk x y hx hy
    have hx' : (∑ i ∈ s, ‖x i * star (w i)‖^2) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum ?_) hx
      intro i hi
      rw [norm_mul, norm_star]
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      simpa using mul_le_mul_of_nonneg_left (hw i hi) (norm_nonneg (x i))
    have hy' : (∑ j ∈ t, ‖z j * y j‖^2) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum ?_) hy
      intro j hj
      rw [norm_mul]
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      simpa using mul_le_mul_of_nonneg_right (hz j hj) (norm_nonneg (y j))
    simpa only [mul_assoc] using hk (fun i => x i * star (w i)) (fun j => z j * y j) hx' hy'
  refine ⟨?_, err, contract, ?_⟩
  · intro α β γ s t u c e a z D hD hc he ha
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (Finset.sum_le_sum ?_) (mix s t c e D hD hc he)
    intro p hp
    have hid : (∑ k ∈ u, c p.1 * (e p.2 * (a p k * z k))) =
        (c p.1 * e p.2) * ∑ k ∈ u, a p k * z k := by simp only [Finset.mul_sum, mul_assoc]
    rw [hid]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha p hp) (abs_nonneg _)
  · intro I J α β γ s t a b u v m K C P B unit hC ha hb hk w z x y hw hz hx hy R Y
    have hr : ∀ p ∈ P, ‖R p‖ ≤ C := by
      intro p hp
      exact contract α β u v (K p) (w p) (z p) C (hw p hp) (hz p hp) (hk p hp) x y hx hy
    have hsum : ‖∑ p ∈ P, Y p‖ ≤ C := by
      apply (norm_sum_le _ _).trans
      refine le_trans (Finset.sum_le_sum ?_) (mix s t a b C hC ha hb)
      intro p hp
      dsimp only [Y]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hr p hp) (abs_nonneg _)
    refine ⟨hr, hsum, ?_⟩
    intro D c f r hd hc
    have herr := err (I × J) γ P m D Y f c r hd hc
    calc
      _ = ‖(∑ p ∈ P, Y p) + ((∑ p ∈ P, D p) - ∑ p ∈ P, Y p)‖ := by
        rw [add_comm, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsum herr)
