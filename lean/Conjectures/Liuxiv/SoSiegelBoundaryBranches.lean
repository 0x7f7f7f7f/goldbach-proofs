import Mathlib

theorem Conjectures.Liuxiv.SoSiegelBoundaryBranches : (∀ (K : Type) [Field K] (n : ℕ), (2 : K) ≠ 0 → 0 < n →
  let I := Fin n ⊕ Fin n
  let M := Matrix I I K
  let J : M := Matrix.fromBlocks 0 1 1 0
  let O := fun g : M => g.transpose * J * g = J
  let E := fun x : I → K => ∀ i : Fin n, x (Sum.inr i) = 0
  let C := fun a b : M => O a ∧ O b ∧ a.det * b.det = (-1 : K)^n
  let W := fun (g : M) (y : I → K) => ∃ x, E x ∧ g.mulVec x = y
  let T := fun a b c d : M => ∃ u v : M,
    O u ∧ O v ∧ u.det = 1 ∧ v.det = 1 ∧
    ∀ x y, (W a x ∧ W b y) ↔ (W c (u.mulVec x) ∧ W d (v.mulVec y))
  (∀ g : M, O g → (∀ x, E x → E (g.mulVec x)) → g.det = 1) ∧
  (∀ a b c d : M, C a b → C c d → (T a b c d ↔ a.det = c.det)) ∧
  (∃ a b c d : M, C a b ∧ C c d ∧ a.det = 1 ∧ c.det = -1 ∧
    ¬ T a b c d ∧ ∀ u v : M, C u v → (T u v a b ↔ ¬ T u v c d))) := by
  intro K _ n h2 hn I M J O E C W T
  have hJ_sq : J * J = 1 := by
    dsimp only [J]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hJ_det_sq : J.det * J.det = 1 := by
    have h := congrArg Matrix.det hJ_sq
    rwa [Matrix.det_mul, Matrix.det_one] at h
  have hJ_det_ne : J.det ≠ 0 := by
    intro h
    simp [h] at hJ_det_sq
  have hdet_sq : ∀ g : M, O g → g.det * g.det = 1 := by
    intro g hg
    have hd := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    have hd' : (g.det * g.det) * J.det = 1 * J.det := by
      calc (g.det * g.det) * J.det = g.det * J.det * g.det := by ring
        _ = J.det := hd
        _ = 1 * J.det := by ring
    exact mul_right_cancel₀ hJ_det_ne hd'
  have hdet_pm : ∀ g : M, O g → g.det = 1 ∨ g.det = -1 := by
    intro g hg
    have hsq : g.det ^ 2 = 1 := by simpa [sq] using hdet_sq g hg
    exact sq_eq_one_iff.mp hsq
  have hdet_ne : ∀ g : M, O g → g.det ≠ 0 := by
    intro g hg h
    have := hdet_sq g hg
    simp [h] at this
  have hinv_mul : ∀ g : M, O g → g⁻¹ * g = 1 := fun g hg =>
    Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr (hdet_ne g hg))
  have hmul_inv : ∀ g : M, O g → g * g⁻¹ = 1 := fun g hg =>
    Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr (hdet_ne g hg))
  have hO_one : O 1 := by
    simp [O]
  have hO_mul : ∀ g₁ g₂ : M, O g₁ → O g₂ → O (g₁ * g₂) := by
    intro g₁ g₂ h₁ h₂
    change (g₁ * g₂).transpose * J * (g₁ * g₂) = J
    rw [Matrix.transpose_mul]
    calc g₂.transpose * g₁.transpose * J * (g₁ * g₂)
        = g₂.transpose * (g₁.transpose * J * g₁) * g₂ := by simp only [mul_assoc]
      _ = g₂.transpose * J * g₂ := by rw [h₁]
      _ = J := h₂
  have hO_inv : ∀ g : M, O g → O g⁻¹ := by
    intro g hg
    change (g⁻¹).transpose * J * g⁻¹ = J
    calc (g⁻¹).transpose * J * g⁻¹
        = (g⁻¹).transpose * (g.transpose * J * g) * g⁻¹ := by rw [hg]
      _ = (g * g⁻¹).transpose * J * (g * g⁻¹) := by
            rw [Matrix.transpose_mul]; simp only [mul_assoc]
      _ = J := by rw [hmul_inv g hg]; simp
  have hstab : ∀ g : M, O g → (∀ x, E x → E (g.mulVec x)) → g.det = 1 := by
    intro g hg hE
    have hg21 : g.toBlocks₂₁ = 0 := by
      ext i j
      have hx : E (Pi.single (Sum.inl j) 1) := by
        intro k
        simp
      have h := hE _ hx i
      simpa [Matrix.mulVec, dotProduct, Matrix.toBlocks₂₁, Pi.single_apply] using h
    have hg_eq : g = Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ 0 g.toBlocks₂₂ := by
      rw [← hg21]
      exact (Matrix.fromBlocks_toBlocks g).symm
    have hg_det : g.det = g.toBlocks₁₁.det * g.toBlocks₂₂.det := by
      conv_lhs => rw [hg_eq]
      exact Matrix.det_fromBlocks_zero₂₁ _ _ _
    have h12 : g.toBlocks₁₁.transpose * g.toBlocks₂₂ = 1 := by
      have hg' : (Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ 0 g.toBlocks₂₂).transpose *
          Matrix.fromBlocks 0 1 1 0 *
          Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ 0 g.toBlocks₂₂ =
          Matrix.fromBlocks 0 1 1 0 := by
        simpa [O, J, ← hg_eq] using hg
      have hb := congrArg Matrix.toBlocks₁₂ hg'
      simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] using hb
    have hdet12 : g.toBlocks₁₁.det * g.toBlocks₂₂.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det h12
    rw [hg_det, hdet12]
  have hT : ∀ a b c d : M, C a b → C c d → (T a b c d ↔ a.det = c.det) := by
    intro a b c d hab hcd
    constructor
    · rintro ⟨u, v, hu, hv, hu1, hv1, hiff⟩
      have hW0 : W b 0 := ⟨0, fun _ => rfl, Matrix.mulVec_zero b⟩
      have hinvE : ∀ x, E x → E ((c⁻¹ * u * a).mulVec x) := by
        intro x hx
        have hWa : W a (a.mulVec x) := ⟨x, hx, rfl⟩
        have hWc : W c (u.mulVec (a.mulVec x)) :=
          ((hiff (a.mulVec x) 0).mp ⟨hWa, hW0⟩).1
        rcases hWc with ⟨x', hx', hcx'⟩
        have heq : (c⁻¹ * u * a).mulVec x = x' := by
          calc (c⁻¹ * u * a).mulVec x
              = (c⁻¹ * u).mulVec (a.mulVec x) := by rw [← Matrix.mulVec_mulVec]
            _ = c⁻¹.mulVec (u.mulVec (a.mulVec x)) := by rw [← Matrix.mulVec_mulVec]
            _ = c⁻¹.mulVec (c.mulVec x') := by rw [← hcx']
            _ = (c⁻¹ * c).mulVec x' := by rw [Matrix.mulVec_mulVec]
            _ = x' := by rw [hinv_mul c hcd.1]; simp
        simpa [heq] using hx'
      have hdet1 : (c⁻¹ * u * a).det = 1 :=
        hstab (c⁻¹ * u * a) (hO_mul _ _ (hO_mul _ _ (hO_inv c hcd.1) hu) hab.1) hinvE
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hu1, mul_one] at hdet1
      have hc_ne : c.det ≠ 0 := hdet_ne c hcd.1
      have hring : c.det⁻¹ * a.det = 1 := by
        rwa [Ring.inverse_eq_inv'] at hdet1
      calc a.det = c.det * (c.det⁻¹ * a.det) := by field_simp [hc_ne]
        _ = c.det * 1 := by rw [hring]
        _ = c.det := by ring
    · intro hac
      have ha_ne : a.det ≠ 0 := hdet_ne a hab.1
      have hb_ne : b.det ≠ 0 := hdet_ne b hab.2.1
      have hc_ne : c.det ≠ 0 := hdet_ne c hcd.1
      have hd_ne : d.det ≠ 0 := hdet_ne d hcd.2.1
      have hbd : b.det = d.det := by
        have h1 : a.det * b.det = c.det * d.det := hab.2.2.trans hcd.2.2.symm
        rw [hac] at h1
        exact mul_left_cancel₀ hc_ne h1
      have hW_iff : ∀ g₁ g₂ : M, O g₁ → O g₂ → ∀ z,
          W g₁ z ↔ W g₂ ((g₂ * g₁⁻¹).mulVec z) := by
        intro g₁ g₂ hg₁ hg₂ z
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv_mul g₁ hg₁, Matrix.mul_one]
        · rintro ⟨x, hx, hz⟩
          refine ⟨x, hx, ?_⟩
          calc g₁.mulVec x
              = (g₁ * g₂⁻¹ * g₂).mulVec x := by
                  rw [Matrix.mul_assoc, hinv_mul g₂ hg₂, Matrix.mul_one]
            _ = (g₁ * g₂⁻¹).mulVec (g₂.mulVec x) := by rw [← Matrix.mulVec_mulVec]
            _ = (g₁ * g₂⁻¹).mulVec ((g₂ * g₁⁻¹).mulVec z) := by rw [hz]
            _ = z := by
                  have hmul : (g₁ * g₂⁻¹) * (g₂ * g₁⁻¹) = 1 := by
                    calc (g₁ * g₂⁻¹) * (g₂ * g₁⁻¹)
                        = g₁ * (g₂⁻¹ * g₂) * g₁⁻¹ := by simp only [mul_assoc]
                      _ = g₁ * 1 * g₁⁻¹ := by rw [hinv_mul g₂ hg₂]
                      _ = 1 := by simp [hmul_inv g₁ hg₁]
                  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      refine ⟨c * a⁻¹, d * b⁻¹, hO_mul c a⁻¹ hcd.1 (hO_inv a hab.1),
        hO_mul d b⁻¹ hcd.2.1 (hO_inv b hab.2.1), ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hac, mul_inv_cancel₀ hc_ne]
      · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hbd, mul_inv_cancel₀ hd_ne]
      · intro x y
        exact and_congr (hW_iff a c hab.1 hcd.1 x) (hW_iff b d hab.2.1 hcd.2.1 y)
  refine ⟨hstab, hT, ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm I := Equiv.swap (Sum.inl i₀) (Sum.inr i₀)
  let s : M := (1 : M).submatrix σ id
  have hs_det : s.det = -1 := by
    have h := Matrix.det_permute σ (1 : M)
    have hsign : Equiv.Perm.sign σ = -1 := by
      exact Equiv.Perm.sign_swap (by simp)
    simpa [s, hsign] using h
  have hs_apply : ∀ i j : I, s i j = if σ i = j then (1 : K) else 0 := by
    intro i j
    change (1 : M) (σ i) j = if σ i = j then (1 : K) else 0
    exact Matrix.one_apply
  have hσ_invol : ∀ i : I, σ (σ i) = i := Equiv.swap_apply_self _ _
  have hσ_eq_iff : ∀ i j : I, σ i = j ↔ σ j = i := by
    intro i j
    constructor <;> intro h <;> rw [← h, hσ_invol]
  have hs_tr : s.transpose = s := by
    ext i j
    simp only [Matrix.transpose_apply, hs_apply, hσ_eq_iff j i]
  have hs_sq : s * s = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hs_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      hσ_invol]
  let τ : I → I := Sum.swap
  have hJ_apply : ∀ i j : I, J i j = if τ i = j then (1 : K) else 0 := by
    intro i j
    cases i with
    | inl a => cases j with
      | inl b => simp [J, τ]
      | inr b =>
        dsimp [J, τ]
        simp only [Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp
        · simp [h]
          exact (ite_eq_right fun heq => h (Sum.inr.inj heq)).symm
    | inr a => cases j with
      | inl b =>
        dsimp [J, τ]
        simp only [Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp
        · simp [h]
          exact (ite_eq_right fun heq => h (Sum.inl.inj heq)).symm
      | inr b => simp [J, τ]
  have hστ : ∀ i : I, τ (σ i) = σ (τ i) := by
    intro i
    cases i with
    | inl a =>
      by_cases h : a = i₀
      · subst h; simp [σ, τ]
      · have h1 : (Sum.inl a : I) ≠ Sum.inl i₀ := by simp [h]
        have h2 : (Sum.inl a : I) ≠ Sum.inr i₀ := by simp
        have h3 : (Sum.inr a : I) ≠ Sum.inl i₀ := by simp
        have h4 : (Sum.inr a : I) ≠ Sum.inr i₀ := by simp [h]
        simp [σ, τ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    | inr a =>
      by_cases h : a = i₀
      · subst h; simp [σ, τ]
      · have h1 : (Sum.inr a : I) ≠ Sum.inl i₀ := by simp
        have h2 : (Sum.inr a : I) ≠ Sum.inr i₀ := by simp [h]
        have h3 : (Sum.inl a : I) ≠ Sum.inl i₀ := by simp [h]
        have h4 : (Sum.inl a : I) ≠ Sum.inr i₀ := by simp
        simp [σ, τ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hs_comm_J : s * J = J * s := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hs_apply, hJ_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hστ]
  have hO_s : O s := by
    change s.transpose * J * s = J
    rw [hs_tr, Matrix.mul_assoc, ← hs_comm_J, ← Matrix.mul_assoc, hs_sq, Matrix.one_mul]
  have hO_pow : ∀ k : ℕ, O (s ^ k) := by
    intro k
    induction k with
    | zero => simpa using hO_one
    | succ k ih =>
      simpa [pow_succ] using hO_mul (s ^ k) s ih hO_s
  have hdet_pow : ∀ k : ℕ, (s ^ k).det = (-1 : K) ^ k := by
    intro k
    rw [Matrix.det_pow, hs_det]
  have h1_ne_neg1 : (1 : K) ≠ -1 := by
    intro h
    exact h2 (by linear_combination h)
  have hCab : C 1 (s ^ n) := by
    refine ⟨hO_one, hO_pow n, ?_⟩
    simp [hdet_pow]
  have hCcd : C s (s ^ (n + 1)) := by
    refine ⟨hO_s, hO_pow (n + 1), ?_⟩
    rw [hs_det, hdet_pow]
    ring
  refine ⟨1, s ^ n, s, s ^ (n + 1), hCab, hCcd, by simp, hs_det, ?_, ?_⟩
  · rw [hT 1 (s ^ n) s (s ^ (n + 1)) hCab hCcd]
    simpa [hs_det] using h1_ne_neg1
  · intro u v huv
    rw [hT u v 1 (s ^ n) huv hCab, hT u v s (s ^ (n + 1)) huv hCcd]
    simp only [Matrix.det_one, hs_det]
    rcases hdet_pm u huv.1 with hu | hu <;> simp [hu, h1_ne_neg1, h1_ne_neg1.symm]
