import Mathlib

private lemma centering_energy (α β : Type) (s : Finset α) (t : Finset β)
    (f g : α → β → ℝ) (a : ℝ)
    (hmean : (∑ k ∈ t, ∑ i ∈ s, f i k) = (t.card : ℝ) * a) :
    (∑ k ∈ t, (((∑ i ∈ s, f i k) - a) ^ 2 + (∑ i ∈ s, g i k) ^ 2)) =
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (f i k * f j k + g i k * g j k)) - (t.card : ℝ) * a ^ 2 := by
  have hsq : ∀ k ∈ t,
      (∑ i ∈ s, f i k) ^ 2 + (∑ i ∈ s, g i k) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i k * f j k + g i k * g j k) := by
    intro k _
    rw [sq, Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum_sq :
      ∑ k ∈ t, ((∑ i ∈ s, f i k) ^ 2 + (∑ i ∈ s, g i k) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (f i k * f j k + g i k * g j k) := by
    calc ∑ k ∈ t, ((∑ i ∈ s, f i k) ^ 2 + (∑ i ∈ s, g i k) ^ 2)
        = ∑ k ∈ t, ∑ i ∈ s, ∑ j ∈ s, (f i k * f j k + g i k * g j k) :=
          Finset.sum_congr rfl hsq
      _ = ∑ i ∈ s, ∑ k ∈ t, ∑ j ∈ s, (f i k * f j k + g i k * g j k) := Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (f i k * f j k + g i k * g j k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hexp :
      ∑ k ∈ t, (((∑ i ∈ s, f i k) - a) ^ 2 + (∑ i ∈ s, g i k) ^ 2) =
      (∑ k ∈ t, ((∑ i ∈ s, f i k) ^ 2 + (∑ i ∈ s, g i k) ^ 2)) -
        2 * a * (∑ k ∈ t, ∑ i ∈ s, f i k) + (t.card : ℝ) * a ^ 2 := by
    have hpt : ∀ k ∈ t,
        ((∑ i ∈ s, f i k) - a) ^ 2 + (∑ i ∈ s, g i k) ^ 2 =
        ((∑ i ∈ s, f i k) ^ 2 + (∑ i ∈ s, g i k) ^ 2) - 2 * a * (∑ i ∈ s, f i k) + a ^ 2 := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsum_sq, hmean]
  ring

theorem Conjectures.Goldbach.MarkedModeCentering : (by
  classical
  exact (∀ (α β : Type) (s : Finset α) (t : Finset β) (f g : α → β → ℝ) (a : ℝ),
    (∑ k ∈ t, ∑ i ∈ s, f i k) = (t.card:ℝ)*a →
    (∑ k ∈ t, (((∑ i ∈ s, f i k)-a)^2+(∑ i ∈ s, g i k)^2)) =
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (f i k*f j k+g i k*g j k))-(t.card:ℝ)*a^2) ∧
    (∀ (α β γ σ δ : Type) (s : Finset α) (ds : Finset β) (t : Finset γ) (m : Finset δ)
    (z : α → ℤ) (w : α → β → ℤ) (p : β → ℤ) (v : α → ℤ)
    (b : α → γ → ℤ) (a : γ → γ → ℤ) (u : γ → σ → ℤ) (i j : σ),
    (∀ d ∈ ds, ∑ q ∈ s, z q*w q d = 0) →
    (∀ q ∈ s, z q ≠ 0 → v q-∑ d ∈ ds, w q d*p d = ∑ x ∈ t, b q x*u x i) →
    (∀ x ∈ t, ∑ q ∈ s, z q*b q x = ∑ y ∈ t, a x y*u y j) →
    (∀ x ∈ t, ∀ y ∈ t, a x y = a y x) →
    let H := ∑ x ∈ t, u x j * ∑ y ∈ t, a x y*u y i
    let M := ∑ q ∈ s, z q*v q
    M = H ∧ ∀ (f g : α → δ → ℝ) (r : ℝ),
      (∑ k ∈ m, ∑ q ∈ s, f q k) = (M:ℝ) → (H:ℝ) = (m.card:ℝ)*r →
      (∑ k ∈ m, (((∑ q ∈ s, f q k)-r)^2+(∑ q ∈ s, g q k)^2)) =
      (∑ q ∈ s, ∑ l ∈ s, ∑ k ∈ m, (f q k*f l k+g q k*g l k))-(m.card:ℝ)*r^2)) := by
  classical
  refine ⟨centering_energy, ?_⟩
  intro α β γ σ δ s ds t m z w p v b a u i j hzW hv hBz hsym H M
  have hM_eq_H : M = H := by
    have hzeroW : ∑ q ∈ s, z q * ∑ d ∈ ds, w q d * p d = 0 := by
      calc ∑ q ∈ s, z q * ∑ d ∈ ds, w q d * p d
          = ∑ q ∈ s, ∑ d ∈ ds, (z q * w q d) * p d := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
        _ = ∑ d ∈ ds, ∑ q ∈ s, (z q * w q d) * p d := Finset.sum_comm
        _ = ∑ d ∈ ds, (∑ q ∈ s, z q * w q d) * p d := by
            refine Finset.sum_congr rfl fun d _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ d ∈ ds, 0 * p d := Finset.sum_congr rfl fun d hd => by rw [hzW d hd]
        _ = 0 := by simp
    have hstep1 : M = ∑ q ∈ s, z q * ∑ x ∈ t, b q x * u x i := by
      have hsub : M - ∑ q ∈ s, z q * ∑ d ∈ ds, w q d * p d =
          ∑ q ∈ s, z q * (v q - ∑ d ∈ ds, w q d * p d) := by
        dsimp only [M]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hzeroW, sub_zero] at hsub
      rw [hsub]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hz : z q = 0
      · simp [hz]
      · rw [hv q hq hz]
    calc M
        = ∑ q ∈ s, z q * ∑ x ∈ t, b q x * u x i := hstep1
      _ = ∑ q ∈ s, ∑ x ∈ t, (z q * b q x) * u x i := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x ∈ t, ∑ q ∈ s, (z q * b q x) * u x i := Finset.sum_comm
      _ = ∑ x ∈ t, (∑ q ∈ s, z q * b q x) * u x i :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x ∈ t, (∑ y ∈ t, a x y * u y j) * u x i :=
          Finset.sum_congr rfl fun x hx => by rw [hBz x hx]
      _ = ∑ x ∈ t, ∑ y ∈ t, u y j * (a y x * u x i) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hsym x hx y hy]
          ring
      _ = ∑ y ∈ t, ∑ x ∈ t, u y j * (a y x * u x i) := Finset.sum_comm
      _ = H := by
          dsimp only [H]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  refine ⟨hM_eq_H, ?_⟩
  intro f g r hf hH
  exact centering_energy α δ s m f g r (by rw [hf, hM_eq_H, hH])
