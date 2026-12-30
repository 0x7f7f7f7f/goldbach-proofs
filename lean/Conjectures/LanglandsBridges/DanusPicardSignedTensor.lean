import Mathlib

theorem Conjectures.LanglandsBridges.DanusPicardSignedTensor : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (f : (I → I) → k),
      (∀ (σ : Equiv.Perm I) x, f (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) • f x) →
      (∀ x, ¬ Function.Injective x → f x = 0) ∧
        ∀ x : I → I, f x = f id * (Matrix.of (fun i j : I => if x i = j then (1 : k) else 0)).det) := by
  classical
  intro k I _ _ _ _ f hf
  have hn (x : I → I) (hx : ¬Function.Injective x) : f x = 0 := by
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨a,b,he,hab⟩ := hx
    have hs : x ∘ Equiv.swap a b = x := by
      funext i
      by_cases h1 : i = a
      · subst i; simp [he]
      by_cases h2 : i = b
      · subst i; simp [he]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have h := hf (Equiv.swap a b) x
    rw [hs, Equiv.Perm.sign_swap hab] at h
    have H : f x = -f x := by simpa using h
    exact (mul_eq_zero.mp (show (2:k) * f x = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp H)).resolve_left (by norm_num)
  refine ⟨hn,fun x => ?_⟩
  by_cases h : Function.Injective x
  · let e := Equiv.ofBijective x (Finite.injective_iff_bijective.mp h)
    have hh : Matrix.of (fun i j : I => if x i = j then (1:k) else 0) =
        (1 : Matrix I I k).submatrix e id := by
      ext i j
      simp [Matrix.one_apply, e]
    rw [hh,Matrix.det_permute, Matrix.det_one, mul_one]
    simpa [e, zsmul_eq_mul, mul_comm] using hf e id
  · rw [hn x h]
    unfold Function.Injective at h
    push Not at h
    obtain ⟨a,b,he,hab⟩ := h
    rw [Matrix.det_zero_of_row_eq hab, mul_zero]
    funext j
    simp [he]
