import Mathlib

private lemma sum_sum_mul_sq_le {α : Type} (s : Finset α) (A B : α → α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, A i j * B i j) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ s, (A i j) ^ 2) * (∑ i ∈ s, ∑ j ∈ s, (B i j) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [Finset.sum_product] using h

private lemma sum_sq_R_eq_col {α β : Type} (s : Finset α) (t : Finset β)
    (a b : α → β → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, a i k * b j k) ^ 2) =
      ∑ k ∈ t, ∑ l ∈ t, (∑ i ∈ s, a i k * a i l) * (∑ j ∈ s, b j k * b j l) := by
  calc (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, a i k * b j k) ^ 2)
      = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, ∑ l ∈ t, (a i k * b j k) * (a i l * b j l) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∑ k ∈ t, ∑ l ∈ t, ∑ j ∈ s, (a i k * a i l) * (b j k * b j l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k ∈ t, ∑ i ∈ s, ∑ l ∈ t, ∑ j ∈ s, (a i k * a i l) * (b j k * b j l) := Finset.sum_comm
    _ = ∑ k ∈ t, ∑ l ∈ t, ∑ i ∈ s, ∑ j ∈ s, (a i k * a i l) * (b j k * b j l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k ∈ t, ∑ l ∈ t, (∑ i ∈ s, a i k * a i l) * (∑ j ∈ s, b j k * b j l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul_sum]

private lemma sum_sq_R_sq_le_mul {α β : Type} (s : Finset α) (t : Finset β)
    (a b : α → β → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, a i k * b j k) ^ 2) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, a i k * a j k) ^ 2) *
        (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, b i k * b j k) ^ 2) := by
  rw [sum_sq_R_eq_col s t a b, sum_sq_R_eq_col s t a a, sum_sq_R_eq_col s t b b]
  have h := sum_sum_mul_sq_le t (fun k l => ∑ i ∈ s, a i k * a i l)
    (fun k l => ∑ j ∈ s, b j k * b j l)
  simpa only [sq] using h

theorem Conjectures.Goldbach.RectangularFourthTrace : (by
  classical
  exact ∀ (α β : Type) (s : Finset α) (t : Finset β) (f g u v : α → β → ℝ) (x : α → ℝ) (y : β → ℝ),
    let R := fun (a b : α → β → ℝ) (i j : α) => ∑ k ∈ t, a i k * b j k
    let T := fun (a : α → β → ℝ) => ∑ i ∈ s, ∑ j ∈ s, (R a a i j)^2
    (∑ k ∈ t, y k * ∑ i ∈ s, x i * f i k)^4 ≤
      (∑ k ∈ t, (y k)^2)^2 * ((∑ i ∈ s, (x i)^2)^2 * T f) ∧
    (∑ i ∈ s, ∑ j ∈ s, R f g i j * R u v i j)^4 ≤ (T f * T g) * (T u * T v)) := by
  intro α β s t f g u v x y
  dsimp only
  constructor
  · have hcs1 : (∑ k ∈ t, y k * ∑ i ∈ s, x i * f i k) ^ 2 ≤
        (∑ k ∈ t, (y k) ^ 2) * (∑ k ∈ t, (∑ i ∈ s, x i * f i k) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq t y (fun k => ∑ i ∈ s, x i * f i k)
    have hexpand : (∑ k ∈ t, (∑ i ∈ s, x i * f i k) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (∑ k ∈ t, f i k * f j k) := by
      calc (∑ k ∈ t, (∑ i ∈ s, x i * f i k) ^ 2)
          = ∑ k ∈ t, ∑ i ∈ s, ∑ j ∈ s, (x i * f i k) * (x j * f j k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ i ∈ s, ∑ k ∈ t, ∑ j ∈ s, (x i * x j) * (f i k * f j k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (x i * x j) * (f i k * f j k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (∑ k ∈ t, f i k * f j k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
    have hcs2 : (∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (∑ k ∈ t, f i k * f j k)) ^ 2 ≤
        (∑ i ∈ s, (x i) ^ 2) ^ 2 * (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * f j k) ^ 2) := by
      have h := sum_sum_mul_sq_le s (fun i j => x i * x j) (fun i j => ∑ k ∈ t, f i k * f j k)
      have hxsq : (∑ i ∈ s, ∑ j ∈ s, (x i * x j) ^ 2) = (∑ i ∈ s, (x i) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rwa [hxsq] at h
    have hsq : ((∑ k ∈ t, y k * ∑ i ∈ s, x i * f i k) ^ 2) ^ 2 ≤
        ((∑ k ∈ t, (y k) ^ 2) * (∑ k ∈ t, (∑ i ∈ s, x i * f i k) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hpow4 : (∑ k ∈ t, y k * ∑ i ∈ s, x i * f i k) ^ 4 =
        ((∑ k ∈ t, y k * ∑ i ∈ s, x i * f i k) ^ 2) ^ 2 := by ring
    rw [hpow4]
    calc ((∑ k ∈ t, y k * ∑ i ∈ s, x i * f i k) ^ 2) ^ 2
        ≤ ((∑ k ∈ t, (y k) ^ 2) * (∑ k ∈ t, (∑ i ∈ s, x i * f i k) ^ 2)) ^ 2 := hsq
      _ = (∑ k ∈ t, (y k) ^ 2) ^ 2 * (∑ k ∈ t, (∑ i ∈ s, x i * f i k) ^ 2) ^ 2 := mul_pow _ _ 2
      _ = (∑ k ∈ t, (y k) ^ 2) ^ 2 *
            (∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (∑ k ∈ t, f i k * f j k)) ^ 2 := by rw [hexpand]
      _ ≤ (∑ k ∈ t, (y k) ^ 2) ^ 2 *
            ((∑ i ∈ s, (x i) ^ 2) ^ 2 * (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * f j k) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  · have hcs : (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) * (∑ k ∈ t, u i k * v j k)) ^ 2 ≤
        (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) ^ 2) *
          (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, u i k * v j k) ^ 2) :=
      sum_sum_mul_sq_le s (fun i j => ∑ k ∈ t, f i k * g j k) (fun i j => ∑ k ∈ t, u i k * v j k)
    have hsq : ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) * (∑ k ∈ t, u i k * v j k)) ^ 2) ^ 2 ≤
        ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) ^ 2) *
          (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, u i k * v j k) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs 2
    have hpow4 : (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) * (∑ k ∈ t, u i k * v j k)) ^ 4 =
        ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) * (∑ k ∈ t, u i k * v j k)) ^ 2) ^ 2 := by ring
    have hfg := sum_sq_R_sq_le_mul s t f g
    have huv := sum_sq_R_sq_le_mul s t u v
    have hfg_nn : 0 ≤ (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * f j k) ^ 2) *
        (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, g i k * g j k) ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hpow4]
    calc ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) * (∑ k ∈ t, u i k * v j k)) ^ 2) ^ 2
        ≤ ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) ^ 2) *
            (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, u i k * v j k) ^ 2)) ^ 2 := hsq
      _ = (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * g j k) ^ 2) ^ 2 *
            (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, u i k * v j k) ^ 2) ^ 2 := mul_pow _ _ 2
      _ ≤ ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, f i k * f j k) ^ 2) *
            (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, g i k * g j k) ^ 2)) *
          ((∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, u i k * u j k) ^ 2) *
            (∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ t, v i k * v j k) ^ 2)) :=
          mul_le_mul hfg huv (sq_nonneg _) hfg_nn
