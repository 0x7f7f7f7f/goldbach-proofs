import Mathlib

theorem Conjectures.LanglandsBridges.V214Part8MiuraFreeJets : (by
  classical
  exact
    let A := MvPolynomial ℕ ℚ
    let X : ℕ → A := MvPolynomial.X
    let q := fun n : ℕ => ((n+1 : ℕ) : A) * X (n+1) +
      ∑ i ∈ Finset.range (n+1), X i * X (n-i)
    let f : A →ₐ[ℚ] A := MvPolynomial.aeval (fun n : ℕ => if n = 0 then X 0 else q (n-1))
    Function.Bijective f ∧ Function.Injective (MvPolynomial.aeval q : A →ₐ[ℚ] A)) := by
  dsimp only
  let q : ℕ → MvPolynomial ℕ ℚ := fun n =>
    ((n + 1 : ℕ) : MvPolynomial ℕ ℚ) * MvPolynomial.X (n + 1) +
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.X i * MvPolynomial.X (n - i)
  let f : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval (fun n : ℕ => if n = 0 then MvPolynomial.X 0 else q (n - 1))
  let F : ∀ n : ℕ, (∀ k < n, MvPolynomial ℕ ℚ) → MvPolynomial ℕ ℚ := fun n ih =>
    match n with
    | 0 => MvPolynomial.X 0
    | m + 1 =>
      MvPolynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) *
        (MvPolynomial.X (m + 1) - ∑ i ∈ (Finset.range (m + 1)).attach,
          ih i.1 (Finset.mem_range.mp i.2) *
          ih (m - i.1) (by have := Finset.mem_range.mp i.2; omega))
  let u : ℕ → MvPolynomial ℕ ℚ := WellFounded.fix Nat.lt_wfRel.wf F
  have hu0 : u 0 = MvPolynomial.X 0 := by
    change WellFounded.fix Nat.lt_wfRel.wf F 0 = MvPolynomial.X 0
    rw [WellFounded.fix_eq]
  have huS : ∀ m : ℕ, u (m + 1) =
      MvPolynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) *
        (MvPolynomial.X (m + 1) - ∑ i ∈ Finset.range (m + 1), u i * u (m - i)) := by
    intro m
    change WellFounded.fix Nat.lt_wfRel.wf F (m + 1) = _
    rw [WellFounded.fix_eq]
    dsimp only [F]
    congr 2
    exact Finset.sum_attach (Finset.range (m + 1)) (fun i => u i * u (m - i))
  let g : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := MvPolynomial.aeval u
  have hgf : g.comp f = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply, f, MvPolynomial.aeval_X]
    cases n with
    | zero =>
      simp only [↓reduceIte, g, MvPolynomial.aeval_X, hu0]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [q, map_add, map_mul, map_natCast, map_sum, g, MvPolynomial.aeval_X]
      rw [huS m]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hnat : ((m + 1 : ℕ) : MvPolynomial ℕ ℚ) = MvPolynomial.C ((m + 1 : ℕ) : ℚ) := by
        simp [map_natCast]
      rw [hnat, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, sub_add_cancel]
  have hfu : ∀ n : ℕ, f (u n) = MvPolynomial.X n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [hu0]
        simp only [f, MvPolynomial.aeval_X, ↓reduceIte]
      | succ m =>
        rw [huS m]
        simp only [map_mul, map_sub, map_sum]
        have hfC : f (MvPolynomial.C (((m + 1 : ℕ) : ℚ)⁻¹)) = MvPolynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) := by
          simp only [f, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hfX : f (MvPolynomial.X (m + 1)) = q m := by
          simp only [f, MvPolynomial.aeval_X, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hsum : ∑ i ∈ Finset.range (m + 1), f (u i) * f (u (m - i)) =
            ∑ i ∈ Finset.range (m + 1), MvPolynomial.X i * MvPolynomial.X (m - i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : i < m + 1 := Finset.mem_range.mp hi
          rw [ih i hlt, ih (m - i) (by omega)]
        rw [hfC, hfX, hsum]
        have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hnat : ((m + 1 : ℕ) : MvPolynomial ℕ ℚ) = MvPolynomial.C ((m + 1 : ℕ) : ℚ) := by
          simp [map_natCast]
        dsimp only [q]
        rw [add_sub_cancel_right, hnat, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  have hfg : f.comp g = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply, g, MvPolynomial.aeval_X, hfu n]
  have hbij : Function.Bijective f :=
    ⟨Function.LeftInverse.injective (fun p => by
        simpa [AlgHom.comp_apply, AlgHom.id_apply] using AlgHom.congr_fun hgf p),
     Function.RightInverse.surjective (fun p => by
        simpa [AlgHom.comp_apply, AlgHom.id_apply] using AlgHom.congr_fun hfg p)⟩
  refine ⟨hbij, ?_⟩
  let shift : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval (fun n : ℕ => MvPolynomial.X (n + 1))
  let unshift : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval (fun n : ℕ => if n = 0 then 0 else MvPolynomial.X (n - 1))
  have hus : unshift.comp shift = AlgHom.id ℚ (MvPolynomial ℕ ℚ) := by
    apply MvPolynomial.algHom_ext
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shift, unshift, MvPolynomial.aeval_X,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hshift_inj : Function.Injective shift :=
    Function.LeftInverse.injective (fun p => by
      simpa [AlgHom.comp_apply, AlgHom.id_apply] using AlgHom.congr_fun hus p)
  have hcomp : (MvPolynomial.aeval q : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ) = f.comp shift := by
    apply MvPolynomial.algHom_ext
    intro n
    simp only [AlgHom.comp_apply, shift, f, MvPolynomial.aeval_X,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [hcomp]
  exact hbij.1.comp hshift_inj
