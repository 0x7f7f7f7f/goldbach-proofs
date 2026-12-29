import Mathlib

theorem Conjectures.LanglandsBridges.EquivariantOperApparentDivisorBound : (by
  classical
  exact
    ∀ (I Γ Y F M : Type*) [Fintype I] [Group Γ] [Fintype Γ] [MulAction Γ I]
      [Field F] [AddCommGroup M] [Module F M]
      (c : I → ℕ) (cartan : I → I → ℤ) (h r : ℕ)
      (H : Y →₀ ℤ) (root : I → Y →₀ ℤ) (div : F → Y →₀ ℤ)
      (sigma : Γ → F ≃+* F) (u : Γ → I → Fˣ)
      (a : I → F) (neg : I → M) (A B : M)
      (par : Set I → Submodule F M),
      let deg := fun z : Y →₀ ℤ => z.sum fun _ e => e
      let s : ℤ := ∑ i, (c i : ℤ)
      let d : ℤ := Fintype.card Γ
      let D := deg H
      let b : ℤ := d * (↑(Finset.univ.sup fun i : I =>
        ∑ j : I, (cartan i j).natAbs) : ℤ)
      let m := - ((- (2*(h : ℤ) + d + b + ((r : ℤ)-1)*D)) / (2*d))
      let zeros := fun i => div (a i) + H - root i
      0 < D → 2*(h : ℤ)-2 < D →
      (∀ f, (f ≠ 0 → deg (div f) = 0)) →
      (∀ i, (a i ≠ 0 → ∀ y, 0 ≤ zeros i y)) →
      (∀ g i, a (g • i) = (u g i : F) * sigma g (a i)) →
      A = B + ∑ i, a i • neg i →
      (∀ J, B ∈ par J) →
      (∀ J i, (i ∈ J → neg i ∈ par J)) →
      (∀ J : Set I, (J ≠ Set.univ →
        (∀ g : Γ, ∀ i, (i ∈ J → g • i ∈ J)) → A ∉ par J)) →
      -s*(b + 2*m*d) ≤ ∑ i, (c i : ℤ) * deg (root i) →
      (∀ i, a i ≠ 0 ∧ (∀ y, 0 ≤ zeros i y) ∧ deg (zeros i) = D - deg (root i)) ∧
      ∑ i, (c i : ℤ) * deg (zeros i) ≤ s * (D + b + 2*m*d)) := by
  classical
  intro I Γ Y F M _ _ _ _ _ _ _ c cartan h r H root div σ u a neg A B par
    deg s d D b m zeros _ _ hd hz he ha hb hn hf hlo
  let J : Set I := {i | a i ≠ 0}
  have hJ : J = Set.univ := by
    by_contra hj
    apply hf J hj
    · intro g i hi
      change a (g • i) ≠ 0
      rw [he]
      exact mul_ne_zero (u g i).ne_zero (fun e => hi ((σ g).injective (e.trans (map_zero (σ g)).symm)))
    rw [ha]
    apply (par J).add_mem (hb J)
    apply (par J).sum_mem
    intro i _
    by_cases h' : a i = 0
    · rw [h', zero_smul]
      exact (par J).zero_mem
    exact (par J).smul_mem _ (hn J i h')
  have hall (i : I) : a i ≠ 0 := show i ∈ J from by rw [hJ]; exact Set.mem_univ _
  have heq (i : I) : deg (zeros i) = D - deg (root i) := by
    let f : (Y →₀ ℤ) →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)
    have h0 : f (div (a i)) = 0 := hd _ (hall i)
    change f (div (a i) + H - root i) = f H - f (root i)
    rw [map_sub, map_add, h0, zero_add]
  refine ⟨fun i => ⟨hall i, hz i (hall i), heq i⟩, ?_⟩
  simp_rw [heq, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  change s * D - _ ≤ _
  linarith only [hlo]
