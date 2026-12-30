import Mathlib

theorem Conjectures.LanglandsBridges.DanusDiscrepancyEntryIdeal : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype I] [Fintype J] [DecidableEq J]
      (x : I → PowerSeries k) (a : I → ℕ) (P Q : (Matrix J J (PowerSeries k))ˣ)
      (u v : J),
      let m := ∏ i, (x i) ^ (2 * a i)
      let A := P.val * Matrix.single u v m * Q.val
      Ideal.span {z | ∃ i j, z = A i j} = Ideal.span {m} ∧
        m.order = 2 * ∑ i, a i • (x i).order) := by
  intro k I J _ _ _ _ x a P Q u v m A
  classical
  have hAdef : A = P.val * Matrix.single u v m * Q.val := rfl
  have hmdef : m = ∏ i, (x i) ^ (2 * a i) := rfl
  have hspan_left : ∀ M N : Matrix J J (PowerSeries k),
      Ideal.span {z | ∃ i j, z = (M * N) i j} ≤
        Ideal.span {z | ∃ i j, z = N i j} := by
    intro M N
    rw [Ideal.span_le]
    rintro z ⟨i, j, rfl⟩
    rw [Matrix.mul_apply]
    apply Ideal.sum_mem
    intro t _
    apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨t, j, rfl⟩
  have hspan_right : ∀ M N : Matrix J J (PowerSeries k),
      Ideal.span {z | ∃ i j, z = (M * N) i j} ≤
        Ideal.span {z | ∃ i j, z = M i j} := by
    intro M N
    rw [Ideal.span_le]
    rintro z ⟨i, j, rfl⟩
    rw [Matrix.mul_apply]
    apply Ideal.sum_mem
    intro t _
    apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨i, t, rfl⟩
  have hS_le_m : Ideal.span {z | ∃ i j, z = Matrix.single u v m i j} ≤
      Ideal.span {m} := by
    rw [Ideal.span_le]
    rintro z ⟨i, j, rfl⟩
    by_cases h : u = i ∧ v = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [Matrix.single_apply_same]
    · have hz : Matrix.single u v m i j = 0 := by
        simp [Matrix.single_apply, h]
      rw [hz]
      exact Ideal.zero_mem _
  have hP : P⁻¹.val * P.val = 1 := Units.inv_mul P
  have hQ : Q.val * Q⁻¹.val = 1 := Units.mul_inv Q
  have hSeq : Matrix.single u v m = P⁻¹.val * A * Q⁻¹.val := by
    rw [hAdef]
    have hcalc : P⁻¹.val * (P.val * Matrix.single u v m * Q.val) * Q⁻¹.val =
        (P⁻¹.val * P.val) * Matrix.single u v m * (Q.val * Q⁻¹.val) := by
      noncomm_ring
    rw [hcalc, hP, hQ, Matrix.one_mul, Matrix.mul_one]
  have hm_mem : m ∈ Ideal.span {z | ∃ i j, z = A i j} := by
    have h1 : m ∈ Ideal.span {z | ∃ i j, z = Matrix.single u v m i j} :=
      Ideal.subset_span ⟨u, v, by simp [Matrix.single_apply_same]⟩
    have h2 : Ideal.span {z | ∃ i j, z = Matrix.single u v m i j} ≤
        Ideal.span {z | ∃ i j, z = A i j} := by
      rw [hSeq]
      exact le_trans (hspan_right (P⁻¹.val * A) Q⁻¹.val) (hspan_left P⁻¹.val A)
    exact h2 h1
  constructor
  · apply le_antisymm
    · rw [hAdef]
      exact le_trans (hspan_right (P.val * Matrix.single u v m) Q.val)
        (le_trans (hspan_left P.val (Matrix.single u v m)) hS_le_m)
    · rw [Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hm_mem
  · have hprod : ∀ s : Finset I,
        (∏ i ∈ s, (x i) ^ (2 * a i)).order =
          ∑ i ∈ s, (2 * a i) • (x i).order := by
      intro s
      induction s using Finset.induction with
      | empty => simp [PowerSeries.order_one]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, PowerSeries.order_mul,
          PowerSeries.order_pow, ih]
    rw [hmdef, hprod]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_nsmul]
    simp [two_nsmul, two_mul]
