import Mathlib

private lemma energy_le_bound {α : Type} (s : Finset α)
    (f g : α → ℝ) (d b : ℝ) (hsmall : ∀ i ∈ s, d < |f i| → |f i * g i| ≤ b) :
    ∑ i ∈ s, (f i * g i) ^ 2 ≤
      d ^ 2 * (∑ i ∈ s, (g i) ^ 2) + ((s.filter fun i => d < |f i|).card : ℝ) * b ^ 2 := by
  have hterm : ∀ i ∈ s, (f i * g i) ^ 2 ≤
      d ^ 2 * (g i) ^ 2 + (if d < |f i| then b ^ 2 else 0) := by
    intro i hi
    by_cases hlt : d < |f i|
    · rw [if_pos hlt]
      have h1 : (f i * g i) ^ 2 ≤ b ^ 2 := by
        rw [← sq_abs (f i * g i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsmall i hi hlt) 2
      have h2 : 0 ≤ d ^ 2 * (g i) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    · rw [if_neg hlt]
      have hle : |f i| ≤ d := le_of_not_gt hlt
      have h1 : (f i) ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs (f i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have h2 : (f i * g i) ^ 2 = (f i) ^ 2 * (g i) ^ 2 := by ring
      rw [h2]
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (g i))]
  calc ∑ i ∈ s, (f i * g i) ^ 2
      ≤ ∑ i ∈ s, (d ^ 2 * (g i) ^ 2 + (if d < |f i| then b ^ 2 else 0)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, d ^ 2 * (g i) ^ 2) + ∑ i ∈ s, (if d < |f i| then b ^ 2 else 0) :=
        Finset.sum_add_distrib
    _ = d ^ 2 * (∑ i ∈ s, (g i) ^ 2) + ((s.filter fun i => d < |f i|).card : ℝ) * b ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]

theorem Conjectures.Goldbach.FourFactorMomentBounds : (by
  classical
  exact ∀ (α : Type) (s : Finset α),
    let E := fun f g : α → ℝ => ∑ i ∈ s, (f i*g i)^2
    let U := fun (f g : α → ℝ) (d b : ℝ) =>
      d^2*(∑ i ∈ s, (g i)^2) + ((s.filter fun i => d < |f i|).card:ℝ)*b^2
    let small := fun (f g : α → ℝ) (d b : ℝ) => ∀ i ∈ s, d < |f i| → |f i*g i| ≤ b
    (∀ (f g : α → ℝ) (C : ℝ), (∀ i ∈ s, f i^2 ≤ C) →
      let A := ∑ i ∈ s, f i^2
      E f g ^ 2 ≤ A * (C * ∑ i ∈ s, g i ^ 4) ∧
      E f g ^ 3 ≤ A^2 * (C * ∑ i ∈ s, g i ^ 6)) ∧
    (∀ (f g h k : α → ℝ) (d b r c M : ℝ),
      small f g d b → small h k r c → U f g d b ≤ M → U h k r c ≤ M →
      E f g ≤ U f g d b ∧ E h k ≤ U h k r c ∧
      |∑ i ∈ s,(f i*g i)*(h i*k i)| ≤ M) ∧
    ∀ (v t w p : α → ℝ) (a b c r : ℝ),
      0 < a → 0 ≤ b → 0 ≤ c → (∀ i ∈ s, 0 ≤ t i) → (∀ i ∈ s, 0 ≤ w i) →
      (∀ i ∈ s, 0 ≤ 1-p i ∧ 1-p i ≤ r) →
      (∀ i ∈ s, t i ≤ a → |v i*p i| ≤ b*w i) → (∀ i ∈ s, |v i*p i| ≤ c) →
      |∑ i ∈ s, v i| ≤ r*(∑ i ∈ s, |v i|)+(b*(∑ i ∈ s, w i)+(c/a)*(∑ i ∈ s, t i))) := by
  intro α s E U small
  refine ⟨?_, ?_, ?_⟩
  · intro f g C hC A
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hE_nonneg : 0 ≤ E f g := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcs1 : E f g ^ 2 ≤ A * ∑ i ∈ s, f i ^ 2 * g i ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i) (fun i => f i * g i ^ 2)
      have hl : ∑ i ∈ s, f i * (f i * g i ^ 2) = E f g :=
        Finset.sum_congr rfl fun i _ => by ring
      have hr : ∑ i ∈ s, (f i * g i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 2 * g i ^ 4 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hl, hr] at h
      exact h
    have hbd4 : ∑ i ∈ s, f i ^ 2 * g i ^ 4 ≤ C * ∑ i ∈ s, g i ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_right (hC i hi) (by positivity)
    constructor
    · calc E f g ^ 2
          ≤ A * ∑ i ∈ s, f i ^ 2 * g i ^ 4 := hcs1
        _ ≤ A * (C * ∑ i ∈ s, g i ^ 4) := mul_le_mul_of_nonneg_left hbd4 hA_nonneg
    · by_cases hE0 : E f g = 0
      · rw [hE0]
        by_cases hne : s.Nonempty
        · obtain ⟨i0, hi0⟩ := hne
          have hC0 : 0 ≤ C := le_trans (sq_nonneg (f i0)) (hC i0 hi0)
          have hg6 : 0 ≤ ∑ i ∈ s, g i ^ 6 := Finset.sum_nonneg fun i _ => by positivity
          have : 0 ≤ A ^ 2 * (C * ∑ i ∈ s, g i ^ 6) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg hC0 hg6)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
      · have hE_pos : 0 < E f g := lt_of_le_of_ne hE_nonneg (Ne.symm hE0)
        have hcs2 : (∑ i ∈ s, f i ^ 2 * g i ^ 4) ^ 2 ≤
            E f g * ∑ i ∈ s, f i ^ 2 * g i ^ 6 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq s
            (fun i => f i * g i) (fun i => f i * g i ^ 3)
          have hl : ∑ i ∈ s, (f i * g i) * (f i * g i ^ 3) = ∑ i ∈ s, f i ^ 2 * g i ^ 4 :=
            Finset.sum_congr rfl fun i _ => by ring
          have hr1 : ∑ i ∈ s, (f i * g i) ^ 2 = E f g := rfl
          have hr2 : ∑ i ∈ s, (f i * g i ^ 3) ^ 2 = ∑ i ∈ s, f i ^ 2 * g i ^ 6 :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [hl, hr1, hr2] at h
          exact h
        have hbd6 : ∑ i ∈ s, f i ^ 2 * g i ^ 6 ≤ C * ∑ i ∈ s, g i ^ 6 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_right (hC i hi) (by positivity)
        have hE4 : E f g ^ 4 ≤ E f g * (A ^ 2 * (C * ∑ i ∈ s, g i ^ 6)) := by
          calc E f g ^ 4
              = (E f g ^ 2) ^ 2 := by ring
            _ ≤ (A * ∑ i ∈ s, f i ^ 2 * g i ^ 4) ^ 2 :=
                pow_le_pow_left₀ (sq_nonneg _) hcs1 2
            _ = A ^ 2 * (∑ i ∈ s, f i ^ 2 * g i ^ 4) ^ 2 := by ring
            _ ≤ A ^ 2 * (E f g * ∑ i ∈ s, f i ^ 2 * g i ^ 6) :=
                mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
            _ = E f g * (A ^ 2 * ∑ i ∈ s, f i ^ 2 * g i ^ 6) := by ring
            _ ≤ E f g * (A ^ 2 * (C * ∑ i ∈ s, g i ^ 6)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd6 (sq_nonneg _)) hE_nonneg
        have hE4' : E f g * E f g ^ 3 ≤ E f g * (A ^ 2 * (C * ∑ i ∈ s, g i ^ 6)) := by
          linarith [show E f g * E f g ^ 3 = E f g ^ 4 by ring]
        exact le_of_mul_le_mul_left hE4' hE_pos
  · intro f g h k d b r c M hsfg hshk hUM1 hUM2
    have h1 : E f g ≤ U f g d b := energy_le_bound s f g d b hsfg
    have h2 : E h k ≤ U h k r c := energy_le_bound s h k r c hshk
    refine ⟨h1, h2, ?_⟩
    have hEfg : 0 ≤ E f g := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hEhk : 0 ≤ E h k := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hM0 : 0 ≤ M := le_trans hEfg (le_trans h1 hUM1)
    have hsq : (∑ i ∈ s, (f i * g i) * (h i * k i)) ^ 2 ≤ M ^ 2 := by
      have hcs : (∑ i ∈ s, (f i * g i) * (h i * k i)) ^ 2 ≤ E f g * E h k :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i * g i) (fun i => h i * k i)
      calc (∑ i ∈ s, (f i * g i) * (h i * k i)) ^ 2
          ≤ E f g * E h k := hcs
        _ ≤ M * M := mul_le_mul (le_trans h1 hUM1) (le_trans h2 hUM2) hEhk hM0
        _ = M ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq hM0
  · intro v t w p a b c r ha hb hc ht hw hp hsmall hcap
    have hterm : ∀ i ∈ s, |v i| ≤ r * |v i| + (b * w i + (c / a) * t i) := by
      intro i hi
      have hsplit : v i = v i * (1 - p i) + v i * p i := by ring
      have htri : |v i| ≤ |v i * (1 - p i)| + |v i * p i| := by
        simpa [← hsplit] using abs_add_le (v i * (1 - p i)) (v i * p i)
      have h1 : |v i * (1 - p i)| ≤ r * |v i| := by
        rw [abs_mul, abs_of_nonneg (hp i hi).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hp i hi).2 (abs_nonneg _)
      have h2 : |v i * p i| ≤ b * w i + (c / a) * t i := by
        by_cases hle : t i ≤ a
        · have hs := hsmall i hi hle
          have hnn : 0 ≤ (c / a) * t i :=
            mul_nonneg (div_nonneg hc ha.le) (ht i hi)
          linarith
        · have hlt : a < t i := lt_of_not_ge hle
          have hca : c ≤ (c / a) * t i := by
            calc c = (c / a) * a := by field_simp [ha.ne']
              _ ≤ (c / a) * t i := mul_le_mul_of_nonneg_left hlt.le (div_nonneg hc ha.le)
          have hbw : 0 ≤ b * w i := mul_nonneg hb (hw i hi)
          linarith [hcap i hi]
      linarith
    calc |∑ i ∈ s, v i|
        ≤ ∑ i ∈ s, |v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, (r * |v i| + (b * w i + (c / a) * t i)) := Finset.sum_le_sum hterm
      _ = r * (∑ i ∈ s, |v i|) + (b * (∑ i ∈ s, w i) + (c / a) * (∑ i ∈ s, t i)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
