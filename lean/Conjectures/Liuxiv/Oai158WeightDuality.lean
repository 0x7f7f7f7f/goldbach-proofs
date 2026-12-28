import Mathlib

theorem Conjectures.Liuxiv.Oai158WeightDuality : (∀ (K : Type) [Field K] [Infinite K] (n : ℕ) (w : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) K), B.det ≠ 0 → (∀ (u : Kˣ) (i k : Fin n), (↑(u ^ (w i + w k)) : K) * B i k = B i k) → ∀ (j : ℤ) (f : Module.Dual K ({k : Fin n // w k = -j} → K)), ∃! x : {i : Fin n // w i = j} → K, ∀ y : {k : Fin n // w k = -j} → K, f y = ∑ i : {i : Fin n // w i = j}, ∑ k : {k : Fin n // w k = -j}, x i * B i.val k.val * y k) := by
  classical
  intro K _ _ n w B hd hb j f
  have hzero (i k : Fin n) (h : w i + w k ≠ 0) : B i k = 0 := by
    by_contra hn
    have hp (u : Kˣ) : u ^ (w i + w k).natAbs = 1 := by
      rw [pow_natAbs_eq_one]
      apply Units.ext
      exact mul_right_cancel₀ hn ((hb u i k).trans (one_mul _).symm)
    have he : (Polynomial.X : Polynomial K) ^ (w i + w k).natAbs = 1 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono
      intro x hx
      have h0 : x ≠ 0 := hx.2
      have ha := congrArg Units.val (hp (Units.mk0 x h0))
      simpa using ha
    have hh := congrArg (Polynomial.eval (0 : K)) he
    simp [zero_pow (Int.natAbs_ne_zero.mpr h)] at hh
  let I := {i : Fin n // w i = j}
  let J := {k : Fin n // w k = -j}
  let a : J → K := fun k => f (Pi.single k 1)
  let b : Fin n → K := fun k => if h : w k = -j then a ⟨k,h⟩ else 0
  have hu : IsUnit B := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨z,hz⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu b
  have hz' (k : J) : (∑ i : I, z i.val * B i.val k.val) = a k := by
    have hk := congrFun hz k.val
    change (∑ i : Fin n, z i * B i k.val) = b k.val at hk
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => w i = j)] at hk
    have he : (∑ i : {i : Fin n // ¬ w i = j}, z i.val * B i.val k.val) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hzero _ _ (by have := i.property; have := k.property; omega),mul_zero]
    rw [he,add_zero] at hk
    simpa [b,k.property] using hk
  refine ⟨fun i => z i.val, ?_, ?_⟩
  · intro y
    have ey : y = ∑ k : J, y k • (Pi.single k 1 : J → K) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [ey,map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,smul_eq_mul,← Finset.sum_mul,hz',mul_comm]
  · intro x hx
    let t : Fin n → K := fun i => if h : w i = j then x ⟨i,h⟩ else 0
    have ht : Matrix.vecMul t B = b := by
      funext k
      change (∑ i : Fin n, t i * B i k) = b k
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => w i = j)]
      have he : (∑ i : {i : Fin n // ¬ w i = j}, t i.val * B i.val k) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [t,i.property]
      rw [he,add_zero]
      by_cases h : w k = -j
      · have hh := hx (Pi.single ⟨k,h⟩ 1)
        have et (i : I) : t i.val = x i := by simp [t,i.property]
        simp_rw [et]
        simpa [b,h,Pi.single_apply,a] using hh.symm
      · rw [show b k = 0 by simp [b,h]]
        apply Finset.sum_eq_zero
        intro i _
        rw [hzero _ _ (by have := i.property; omega),mul_zero]
    have he := (Matrix.vecMul_injective_iff_isUnit.mpr hu) (ht.trans hz.symm)
    funext i
    simpa [t,i.property] using congrFun he i.val
