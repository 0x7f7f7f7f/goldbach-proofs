import Mathlib

theorem Conjectures.Liuxiv.Char2AlternatingTrace : (∀ (k : Type) [Field k] [Fintype k] [CharP k 2]
    (V : Type) [AddCommGroup V] [Module k V] [Fintype V] [DecidableEq V]
    (B : V →ₗ[k] V →ₗ[k] k) (T : V →ₗ[k] V) (τ : k →+ ZMod 2),
    (∀ x, B x x = 0) → (∀ x, (∀ y, B x y = 0) → x = 0) →
    Function.Involutive T → (∀ x y, B (T x) (T y) = B x y) → τ ≠ 0 →
    let S := fun (D : V →ₗ[k] V) (y : V) =>
      ∑ x : V, if τ (B x (D x) + B x y) = 0 then (1 : ℤ) else -1
    ∃ z : V, T z = z ∧ (z = 0 ↔ ∀ x, B x (T x) = 0) ∧
      ∀ g : V ≃ₗ[k] V, (∀ x y, B (g x) (g y) = B x y) →
        ∀ y, S (g.toLinearMap.comp (T.comp g.symm.toLinearMap)) y =
          if y = g z then (Fintype.card V : ℤ) else 0) := by
  intro k _ _ _ V _ _ _ _ B T τ halt hnd hT hB hτ S
  have detect (b : k) (h : ∀ c : k, τ (c * b) = 0) : b = 0 := by
    by_contra hb
    apply hτ
    apply AddMonoidHom.ext
    intro a
    simpa [div_mul_cancel₀ a hb] using h (a / b)
  have sym (x y : V) : B x y = B y x := by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)).symm
  have sep (x : V) (h : ∀ y, τ (B x y) = 0) : x = 0 := by
    apply hnd
    intro y
    apply detect
    intro c
    simpa only [map_smul, smul_eq_mul] using h (c • y)
  let χ : ZMod 2 → ℤ := fun a => if a = 0 then 1 else -1
  have cancel (f : V → ZMod 2) (a : V) (c : ZMod 2) (hc : c ≠ 0)
      (hf : ∀ x, f (a + x) = c + f x) : (∑ x, χ (f x)) = 0 := by
    have flip : ∀ b e : ZMod 2, b ≠ 0 → χ (b + e) = -χ e := by decide
    apply neg_eq_self.mp
    rw [← Finset.sum_neg_distrib]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft a) (fun x => χ (f x)))
    apply Finset.sum_congr rfl
    intro x _
    exact (congrArg χ (hf x) |>.trans (flip c (f x) hc)).symm
  let F : V → V → ZMod 2 := fun y x => τ (B x (T x) + B x y)
  have addF (y a x : V) : F y (a + x) = F y a + F y x := by
    have cross : B x (T a) = B a (T x) := by
      rw [sym x (T a), ← hB a (T x), hT x]
    unfold F
    rw [← map_add τ]
    apply congrArg τ
    simp only [map_add, LinearMap.add_apply, cross]
    have h := CharTwo.add_self_eq_zero (B a (T x))
    calc
      _ = B a (T a) + B a y + (B x (T x) + B x y) + (B a (T x) + B a (T x)) := by abel
      _ = _ := by rw [h, add_zero]
  have total : (∑ y, S T y) = (Fintype.card V : ℤ) := by
    change (∑ y, ∑ x, χ (F y x)) = _
    rw [Finset.sum_comm, Fintype.sum_eq_single (0 : V)]
    · simp [F, χ]
    · intro x hx
      have hn : ¬ ∀ y, τ (B x y) = 0 := fun h => hx (sep x h)
      obtain ⟨a, ha⟩ := not_forall.mp hn
      apply cancel (fun y => F y x) a _ ha
      intro y
      simp only [F, map_add]
      abel
  have nz : (∑ y, S T y) ≠ 0 := by
    rw [total]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have zero_of_ne (y : V) (hy : S T y ≠ 0) (x : V) : F y x = 0 := by
    by_contra h
    exact hy (cancel (F y) x _ h (addF y x))
  have hz0 := zero_of_ne z hz
  have unique (y : V) (hy : ∀ x, F y x = 0) : y = z := by
    apply sub_eq_zero.mp
    apply sep
    intro x
    rw [sym, map_sub, map_sub]
    apply sub_eq_zero.mpr
    have h : F y x = F z x := (hy x).trans (hz0 x).symm
    simp only [F, map_add, add_right_inj] at h
    exact h
  refine ⟨z, unique (T z) ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x
    have h := hz0 (T x)
    unfold F at h ⊢
    rw [hT x, sym (T x) x, ← hB (T x) z, hT x] at h
    exact h
  · intro h x
    apply detect
    intro c
    obtain ⟨a, rfl⟩ := surjective_frobenius k 2 c
    simpa [F, h, map_smul, LinearMap.smul_apply, smul_eq_mul,
      frobenius_def, pow_two, mul_assoc] using hz0 (a • x)
  · intro h
    symm
    apply unique
    intro x
    simp [F, h]
  · intro g hg y
    have he : S (g.toLinearMap.comp (T.comp g.symm.toLinearMap)) y = S T (g.symm y) := by
      unfold S
      rw [← Equiv.sum_comp g.toEquiv]
      apply Finset.sum_congr rfl
      intro x _
      have he' : B (g x) y = B x (g.symm y) := by
        simpa using hg x (g.symm y)
      simp only [LinearEquiv.coe_toEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, hg, he']
    rw [he]
    split_ifs with h
    · rw [h, g.symm_apply_apply]
      change (∑ x, χ (F z x)) = _
      simp [hz0, χ]
    · by_contra hne
      exact h (g.symm_apply_eq.mp (unique _ (zero_of_ne _ hne)))
