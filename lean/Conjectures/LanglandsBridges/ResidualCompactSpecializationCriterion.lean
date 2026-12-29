import Mathlib

theorem Conjectures.LanglandsBridges.ResidualCompactSpecializationCriterion : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (δ n : ℕ), 0 < δ →
      let V := fun m : ℕ => Fin m → E
      let Q := Fin n
      ∀ (v : Q → ℤ → ℕ) (c u : Q → ℕ → ℕ) (b : Q → ℕ),
        (∀ q i, i < 0 ∨ (δ : ℤ) ≤ i → v q i = 0) →
        (∀ q (i : ℕ), c q i = v q i + v q ((i : ℤ) - 1)) →
        let C := fun q i => V (c q i)
        let U := fun q i => V (u q i)
        ∀ (D : ∀ q i, C q (i+1) →ₗ[E] C q i)
          (d : ∀ q i, U q (i+1) →ₗ[E] U q i)
          (f : ∀ q i, U q i →ₗ[E] C q (i+1))
          (r : ∀ q, V (b q) →ₗ[E] (C q 0 →ₗ[E] E)),
          (∀ q, Function.Surjective (D q 0)) →
          (∀ q i (x : C q (i+1)),
            (D q i x = 0 ↔ ∃ y, D q (i+1) y = x)) →
          (∀ q i, Function.Surjective (f q i)) →
          (∀ q i x, D q (i+1) (f q (i+1) x) = f q i (d q i x)) →
          (∀ q g x, r q g (D q 0 x) = 0) →
          (∀ q, δ = 1 ∨
            (∃ (a : ℤ → ℕ) (h : ∀ i : ℕ, V (a ((i : ℤ) - 1)) →ₗ[E] V (a (i+1)))
              (j : ∀ i : ℕ, V (a (i+1)) →ₗ[E] U q i)
              (π : ∀ i : ℕ, U q i →ₗ[E] V (a i)),
              (∀ i, Function.Surjective (h i)) ∧
              (∀ i x, j i (h i x) = 0) ∧
              (∀ i x, (π i x = 0 ↔ ∃ y, j i y = x)) ∧
              (∀ i x, π i (d q i x) = 0)) ∨
            (∀ i x, d q i x = 0)) →
          let split := ∀ q (x : C q 0), x ≠ 0 → ∃ g, r q g x = 1
          (∀ q i, i ≠ 0 → v q i = 0) ∧
          (∀ q, Nonempty (C q 0 ≃ₗ[E] V (v q 0))) ∧
          (∀ q g x, r q g x = 0) ∧
          (∀ (a b' : ℤ → ℕ) (s : ℤ → ℕ → ℕ) (l : Q → ℤ)
            (cmp : ∀ i, V (a i) →ₗ[E] V (b' i)),
            (∀ i, s i 0 = 0) →
            (∀ i (q : Q), s i (q.val + 1) ≤ s i q.val + v q (i - l q)) →
            (∀ i, Module.finrank E ↥(LinearMap.ker (cmp (i+1))) +
              Module.finrank E (V (b' i) ⧸ LinearMap.range (cmp i)) ≤ s i n) →
            (split → ∀ i, Function.Bijective (cmp i)) ∧
            ((∃ i, ¬ Function.Bijective (cmp i)) →
              ∃ (q : Q) (x : C q 0), x ≠ 0 ∧ ∀ g, r q g x ≠ 1))) := by
  classical
  intro E _ _ δ n _ V Q v c u b hv hc C U D d f r hD hex hf comm hr casesQ split
  have dimV (i : ℕ) : Module.finrank E (V i) = i := by simp [V]
  have support (q : Q) (i : ℤ) (hi : i ≠ 0) : v q i = 0 := by
    by_cases lo : i < 0
    · exact hv q i (.inl lo)
    by_cases one : δ = 1
    · exact hv q i (.inr (by omega))
    have dzero : ∀ a x, d q a x = 0 := by
      rcases casesQ q with ho | ⟨a,h,j,π,hs,hj,hπ,hd⟩ | h
      · exact (one ho).elim
      · intro l x
        obtain ⟨y,e⟩ := (hπ l _).mp (hd l x)
        obtain ⟨z,rfl⟩ := hs l y
        exact e.symm.trans (hj l z)
      · exact h
    have Dzero (l : ℕ) (x : C q (l+1+1)) : D q (l+1) x = 0 := by
      obtain ⟨y,rfl⟩ := hf q (l+1) x
      rw [comm,dzero,map_zero]
    let l := i.toNat - 1
    have zero (x : C q (l+1+1)) : x = 0 := by
      obtain ⟨y,he⟩ := (hex q (l+1) x).mp (Dzero l x)
      exact he.symm.trans (Dzero (l+1) y)
    have hdim : Module.finrank E (V (c q (l+1+1))) = 0 :=
      Module.finrank_zero_iff.mpr ⟨fun x y => (zero x).trans (zero y).symm⟩
    rw [dimV,hc,show (((l+1+1 : ℕ) : ℤ) - 1) = i by unfold l; omega] at hdim
    omega
  have c0 (q : Q) : c q 0 = v q 0 := by
    rw [hc,Nat.cast_zero,support q (0-1) (by omega),add_zero]
  have vanish (q : Q) (g : V (b q)) (x : C q 0) : r q g x = 0 := by
    obtain ⟨y,rfl⟩ := hD q x
    exact hr q g y
  refine ⟨support,fun q => ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩,vanish,?_⟩
  · change Module.finrank E (V (c q 0)) = _
    rw [c0]
  intro a b' s l cmp base step bound
  have criterion (hs : split) (i : ℤ) : Function.Bijective (cmp i) := by
    have vz (q : Q) (j : ℤ) : v q j = 0 := by
      by_cases hj : j = 0
      · subst j
        have zero (x : C q 0) : x = 0 := by
          by_contra h
          obtain ⟨g,hg⟩ := hs q x h
          exact zero_ne_one ((vanish q g x).symm.trans hg)
        have hdim : Module.finrank E (V (c q 0)) = 0 :=
          Module.finrank_zero_iff.mpr ⟨fun x y => (zero x).trans (zero y).symm⟩
        rwa [dimV,c0] at hdim
      · exact support q j hj
    have sz (j : ℤ) (m : ℕ) (hm : m ≤ n) : s j m = 0 := by
      induction m with
      | zero => exact base j
      | succ m ih =>
        have h := step j ⟨m,hm⟩
        change s j (m+1) ≤ s j m + _ at h
        rw [vz,ih (by omega),add_zero] at h
        exact Nat.eq_zero_of_le_zero h
    have h := bound (i-1)
    have h' := bound i
    rw [sub_add_cancel,sz _ _ le_rfl] at h
    rw [sz _ _ le_rfl] at h'
    constructor
    · apply LinearMap.ker_eq_bot.mp
      exact Submodule.finrank_eq_zero.mp (by omega)
    · apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      have eq := (cmp i).range.finrank_quotient_add_finrank
      omega
  refine ⟨criterion,?_⟩
  rintro ⟨i,bad⟩
  by_contra h
  apply bad
  apply criterion
  intro q x hx
  by_contra hn
  exact h ⟨q,x,hx,fun g hg => hn ⟨g,hg⟩⟩
