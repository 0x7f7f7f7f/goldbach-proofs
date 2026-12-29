import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.ExactMinorCertificate : (∀ (D A B Z : Finset ℕ) (m d : ℕ → ℝ), (∀ x ∈ D, 0 ≤ m x) → (∑ x ∈ D, if x ∈ A then -m x else m x) = 0 → (∑ x ∈ D, if x ∈ B then -m x else m x) = 0 → ((A ⊆ B ∧ Z = B \ A) ∨ (Disjoint A B ∧ Z = D \ (A ∪ B))) → (∀ i ∈ D, m i = 0 → d i = 0) → ∀ (C : Matrix ↥(D \ Z) ↥(D \ Z) ℤ) (p : ℕ), Nat.Prime p → ¬ (p : ℤ) ∣ C.det → (∀ r, ∑ j, (C r j : ℝ) * d j.1 = 0) → ∀ i ∈ D, d i = 0) := by
  classical
  intro D A B Z m d hm ha hb hZ hd C p _ hp hsys i hi
  by_cases hz : i ∈ Z
  · apply hd i hi
    rcases hZ with ⟨hab,rfl⟩|⟨hab,rfl⟩
    · have h := congrArg₂ (· - ·) ha hb
      rw [← Finset.sum_sub_distrib, sub_zero] at h
      have z := (Finset.sum_eq_zero_iff_of_nonneg (f := fun x =>
        (if x ∈ A then -m x else m x) - (if x ∈ B then -m x else m x)) (s := D) (by
          intro x hx
          by_cases hxA : x ∈ A
          · simp [hxA, hab hxA]
          · by_cases hxB : x ∈ B <;> simp [hxA,hxB] <;> linarith [hm x hx])).mp h i hi
      obtain ⟨ib,ia⟩ := Finset.mem_sdiff.mp hz
      simp only [ite_eq_right ia, ite_eq_left ib] at z
      linarith
    · have h := congrArg₂ (· + ·) ha hb
      rw [← Finset.sum_add_distrib, add_zero] at h
      have z := (Finset.sum_eq_zero_iff_of_nonneg (f := fun x =>
        (if x ∈ A then -m x else m x) + (if x ∈ B then -m x else m x)) (s := D) (by
          intro x hx
          by_cases hxA : x ∈ A
          · simp [hxA, Finset.disjoint_left.mp hab hxA]
          · by_cases hxB : x ∈ B <;> simp [hxA,hxB] <;> linarith [hm x hx])).mp h i hi
      have hnot := (Finset.mem_sdiff.mp hz).2
      have ia : i ∉ A := fun h => hnot (Finset.mem_union_left _ h)
      have ib : i ∉ B := fun h => hnot (Finset.mem_union_right _ h)
      simp only [ite_eq_right ia, ite_eq_right ib] at z
      linarith
  · let f := Int.castRingHom ℝ
    let M := f.mapMatrix C
    have nz : C.det ≠ 0 := fun h => hp (h ▸ dvd_zero _)
    have hn : M.det ≠ 0 := by
      rw [show M = f.mapMatrix C from rfl, ← RingHom.map_det]
      change (C.det : ℝ) ≠ 0
      exact_mod_cast nz
    have inj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hn)
    have he : M.mulVec (fun j => d j.1) = 0 := funext fun r => hsys r
    have hv := inj (he.trans M.mulVec_zero.symm)
    exact congrFun hv ⟨i, Finset.mem_sdiff.mpr ⟨hi,hz⟩⟩
