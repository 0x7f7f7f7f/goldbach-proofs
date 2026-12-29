import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDefs

/-! A nilpotent difference between conjugates forces the conjugating matrix
to preserve the filtration, provided its zero-weight part commutes with
the diagonal operator. -/

noncomputable section
namespace PW
namespace Fil

open UPEC (Mat Vec)
variable {k : Type} [Field k] {n : ℕ}

theorem lowest (μ : Fin n → k) (r : Fin n → ℚ) (C B : Mat k n)
    (hrel : ∀ i j, C i j ≠ 0 → r j < r i ∨ μ j = μ i)
    (hr : ∀ i j, μ i = μ j → r i = r j)
    (hn : IsNilpotent C)
    (he : C * B = B * Matrix.diagonal μ - Matrix.diagonal μ * B) :
    ∀ i j, r i < r j → B i j = 0 := by
  classical
  intro i j hij
  by_contra hne
  let S := Finset.univ.filter (fun l => B l j ≠ 0)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image S r ⟨i, hi⟩
  have hlow (l) (hl : r l < r t) : B l j = 0 := by
    by_contra h
    exact hl.not_ge (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hp (m : ℕ) (l) (hl : r l ≤ r t) :
      (C ^ m * B) l j = (μ j - μ l) ^ m * B l j := by
    induction m generalizing l with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      calc
        _ = (μ j - μ l)^m * (C * B) l j := by
          conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hc : C l u = 0
          · simp [hc]
          rcases hrel l u hc with hu | hu
          · rw [ih u (hu.le.trans hl), hlow u (hu.trans_le hl)]
            simp
          · rw [ih u ((hr u l hu).le.trans hl), hu, mul_left_comm]
        _ = _ := by
          rw [he, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, pow_succ]
          ring
  obtain ⟨m, hm⟩ := hn
  have h := hp m t le_rfl
  rw [hm, zero_mul, Matrix.zero_apply] at h
  have hmu : μ j ≠ μ t := fun e => ((hmin i hi).trans_lt hij).ne (hr t j e.symm)
  exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hmu))
    (Finset.mem_filter.mp ht).2) h.symm

open Module (Basis)

theorem coord (b : Basis (Fin n) k (Vec k n)) (D x : Module.End k (Vec k n))
    (μ : Fin n → k) (hd : LinearMap.toMatrix b b D = Matrix.diagonal μ)
    (a : k) (ha : D*x-x*D = a • x)
    (i j : Fin n) (h : LinearMap.toMatrix b b x i j ≠ 0) :
    μ i - μ j = a := by
  have he := congrArg (fun z => LinearMap.toMatrix b b z i j) ha
  simp only [map_sub, LinearMap.toMatrix_mul, hd, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, map_smul, Matrix.smul_apply, smul_eq_mul] at he
  apply mul_right_cancel₀ h
  rwa [sub_mul, mul_comm (μ j)]

variable [CharZero k]

theorem relation (b : Basis (Fin n) k (Vec k n)) (D : Module.End k (Vec k n))
    (μ : Fin n → k) (hd : LinearMap.toMatrix b b D = Matrix.diagonal μ)
    (f : k →ₗ[ℚ] ℚ) (x : Module.End k (Vec k n))
    (hx : x ∈ Submodule.span k {y | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*y-y*D=a • y}) :
    ∀ i j, LinearMap.toMatrix b b x i j ≠ 0 → f (μ j) < f (μ i) ∨ μ j = μ i := by
  intro i j
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, hp, ha⟩ := hy
    intro h
    have he := coord b D y μ hd a ha i j h
    rcases hp with hp | hp
    · left
      rw [← he, map_sub, sub_pos] at hp
      exact hp
    · exact Or.inr (sub_eq_zero.mp (he.trans hp)).symm
  | zero => simp
  | add u v _ _ hu hv =>
    intro h
    by_cases he : LinearMap.toMatrix b b u i j = 0
    · apply hv
      simpa [Matrix.add_apply, he] using h
    · exact hu he
  | smul a u _ hu =>
    intro h
    apply hu
    intro he
    exact h (by simp [Matrix.smul_apply, he])

theorem preserve (b : Basis (Fin n) k (Vec k n)) (D : Module.End k (Vec k n))
    (μ : Fin n → k) (hd : LinearMap.toMatrix b b D = Matrix.diagonal μ)
    (f : k →ₗ[ℚ] ℚ) (g g' : Module.End k (Vec k n)) (hinv : g' * g = 1)
    (hn : IsNilpotent (g * D * g' - D))
    (hx : g * D * g' - D ∈
      Submodule.span k {y | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*y-y*D=a • y}) :
    ∀ i j, f (μ i) < f (μ j) → LinearMap.toMatrix b b g i j = 0 := by
  apply lowest μ (fun i => f (μ i)) _ _ (relation b D μ hd f _ hx)
    (fun _ _ h => congrArg f h)
  · obtain ⟨m, hm⟩ := hn
    exact ⟨m, by rw [LinearMap.toMatrix_pow, hm, map_zero]⟩
  · rw [← hd, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_mul, ← map_sub, sub_mul, mul_assoc _ g' g, hinv, mul_one]

end Fil
end PW
