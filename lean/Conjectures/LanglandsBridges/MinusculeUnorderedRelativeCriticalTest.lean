import Mathlib

theorem Conjectures.LanglandsBridges.MinusculeUnorderedRelativeCriticalTest : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [CharP k 2] [Field E] [CharZero E]
      (n : ℕ), 1 ≤ n →
      let J := Fin n
      let I := Fin 16
      let Jets := I → J → k
      let G := Equiv.Perm J
      (∀ (A B : Type) [Monoid A] [Monoid B] (res : A →* B) (perm : G →* B),
        (Function.Bijective res → ∃! ext : G →* A, res.comp ext = perm)) ∧
      ∀ (a : Jets) (tor u b : J → k),
        let d := fun (x : Jets) (z : J → k) =>
          (∑ i : I, ∑ j : J, ∑ l : J, if j.val + l.val + 1 = n then a i j * x i l else 0) +
          ∑ j, (b j + tor j) * z j
        let critical := ∀ x z, d x z = 0
        (a = 0 → tor = u) →
        (a = 0 → 5 ≤ n → ∀ j : J, (j.val = 1 → u j = 0)) →
        (critical ↔ a = 0 ∧ u = b) ∧
        ∀ (U W : Type) [AddCommGroup U] [Module E U]
          [AddCommGroup W] [Module E W]
          (pull : U →ₗ[E] W) (trace : W →ₗ[E] U) (sw : G →* Module.End E W),
          ((¬ critical → ∀ x : U, x = 0) →
           (∀ g x, sw g (pull x) = pull x) →
           (∀ x, trace (pull x) = (Fintype.card G : E) • x) →
           (∀ y, pull (trace y) = ∑ g : G, sw g y) →
           let fixed := Submodule.span E {y : W | ∀ g, sw g y = y}
           (∃ e : U ≃ₗ[E] ↥fixed, ∀ x, (e x).val = pull x) ∧
           (((∃ x : U, x ≠ 0) ∨ (∃ y ∈ fixed, y ≠ 0)) → a = 0 ∧ u = b) ∧
           (5 ≤ n → (∃ j : J, j.val = 1 ∧ b j ≠ 0) →
             (∀ x : U, x = 0) ∧ fixed = ⊥))) := by
  classical
  intro k E _ _ _ _ n hn J I Jets G
  constructor
  · intro A B _ _ res perm h
    let e := MulEquiv.ofBijective res h
    refine ⟨e.symm.toMonoidHom.comp perm, ?_, ?_⟩
    · ext x
      exact e.apply_symm_apply _
    intro g hg
    ext x
    apply h.1
    exact (DFunLike.congr_fun hg x).trans (e.apply_symm_apply _).symm
  intro a tor u b d critical ht hu
  have hjzero (i : I) (j : J) : (0:Jets) i j = 0 := rfl
  have dbl (x : k) : x+x = 0 := by
    rw [← two_mul, show (2:k) = 0 by simpa using CharP.cast_eq_zero k 2, zero_mul]
  have iff' : critical ↔ a = 0 ∧ u = b := by
    constructor
    · intro h
      have ha : a = 0 := by
        funext i j
        let l : J := ⟨n-1-j.val,by omega⟩
        have hj : j.val+l.val+1 = n := by dsimp [l]; omega
        have e := h (fun r t => if r = i then if t = l then 1 else 0 else 0) 0
        unfold d at e
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at e
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j, Finset.sum_eq_single l] at e
        · simpa [hj,hjzero] using e
        · intro t _ hne; simp [hne]
        · simp
        · intro t _ hne
          have he : t.val+l.val+1 ≠ n := by
            intro he
            apply hne
            exact Fin.ext (by omega)
          rw [Finset.sum_eq_single l]
          · simp [he]
          · intro r _ hr; simp [hr]
          · simp
        · simp
        · intro r _ hr; simp [hr]
        · simp
      refine ⟨ha,?_⟩
      funext j
      have e := h 0 (fun t => if t = j then 1 else 0)
      have e' : b j + u j = 0 := by simpa [d, ht ha, mul_ite, hjzero] using e
      exact add_left_cancel (e'.trans (dbl (b j)).symm)
    · rintro ⟨ha,he⟩ x z
      simp [d,ht ha,ha,he,dbl,hjzero]
  refine ⟨iff',?_⟩
  intro U W _ _ _ _ pull trace sw hzero hinv htr hsum fixed
  have hc : (Fintype.card G : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hi : Function.Injective pull := by
    intro x y he
    have h := congrArg trace he
    rw [htr,htr] at h
    exact (smul_right_injective U hc) h
  have ran : fixed = LinearMap.range pull := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro y hy
      change ∀ g, sw g y = y at hy
      refine ⟨(Fintype.card G : E)⁻¹ • trace y, ?_⟩
      rw [map_smul, hsum]
      simp only [hy, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E]
      exact inv_smul_smul₀ hc y
    · rintro _ ⟨x,rfl⟩
      exact Submodule.subset_span (hinv · x)
  have vanish (h : ¬critical) : (∀ x : U, x = 0) ∧ fixed = ⊥ := by
    refine ⟨hzero h,?_⟩
    rw [ran]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [hzero h x,map_zero,LinearMap.zero_apply]
  refine ⟨?_,?_,?_⟩
  · rw [ran]
    exact ⟨LinearEquiv.ofInjective pull hi,fun _ => rfl⟩
  · intro h
    apply iff'.mp
    by_contra he
    obtain ⟨h1,h2⟩ := vanish he
    rcases h with ⟨x,hx⟩ | ⟨y,hy,hny⟩
    · exact hx (h1 x)
    · rw [h2] at hy
      exact hny hy
  · rintro hn' ⟨j,hj,hnz⟩
    apply vanish
    intro he
    obtain ⟨ha,hb⟩ := iff'.mp he
    exact hnz (hb ▸ hu ha hn' j hj)
