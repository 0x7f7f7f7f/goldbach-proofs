import Mathlib

namespace TraceSeat

theorem transpose {R C D : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    [AddCommGroup D] [Module R D] [Module.Free R D] [Module.Finite R D]
    (i : D →ₗ[R] C) (hi : Function.Injective i)
    (hr : Module.finrank R (LinearMap.range i) = Module.finrank R C) :
    ∃ (e : C ≃ₗ[R] Module.Dual R D) (f : D ≃ₗ[R] Module.Dual R C),
      ∀ x, e (i x) = i.dualMap (f x) := by
  obtain ⟨u, a, t, ht⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq (Module.finBasis R C) hr
  let v := t.map (LinearEquiv.ofInjective i hi).symm
  have hv (j : Fin (Module.finrank R C)) : i (v j) = a j • u j := by
    rw [show v j = (LinearEquiv.ofInjective i hi).symm (t j) from t.map_apply _ j,
      LinearEquiv.ofInjective_symm_apply, ht]
  let e := u.equiv v.dualBasis (Equiv.refl _)
  let f := v.equiv u.dualBasis (Equiv.refl _)
  have he (j : Fin (Module.finrank R C)) : e (u j) = v.dualBasis j :=
    Module.Basis.equiv_apply _ _ _ _
  have hf (j : Fin (Module.finrank R C)) : f (v j) = u.dualBasis j :=
    Module.Basis.equiv_apply _ _ _ _
  have h : e.toLinearMap.comp i = i.dualMap.comp f.toLinearMap := by
    apply v.ext
    intro j
    change e (i (v j)) = i.dualMap (f (v j))
    rw [hv, map_smul, he, hf]
    apply v.ext
    intro l
    rw [LinearMap.smul_apply, LinearMap.dualMap_apply, hv, map_smul,
      Module.Basis.dualBasis_apply_self, Module.Basis.dualBasis_apply_self]
    by_cases hj : l = j <;> simp [hj]
  exact ⟨e, f, LinearMap.congr_fun h⟩

end TraceSeat

namespace TraceSeat

theorem extend {R B G : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing B] [Algebra R B] [Module.Free R B] [Module.Finite R B] [Group G] [Fintype G]
    (ρ : G →* (B ≃ₐ[R] B)) (C : Submodule R B)
    (hc : ∀ x : B, (x ∈ C ↔ (∀ g : G, ρ g x = x))) :
    Function.Surjective C.subtype.dualMap := by
  classical
  let δ : B →ₗ[R] (G → B) := LinearMap.pi fun g =>
    (ρ g).toLinearMap - LinearMap.id
  have hker (x : B) : x ∈ C ↔ δ.rangeRestrict x = 0 := by
    rw [hc, Subtype.ext_iff]
    change (∀ g : G, ρ g x = x) ↔ (fun g => ρ g x - x) = (0 : G → B)
    simp only [funext_iff, Pi.zero_apply, sub_eq_zero]
  let : Module.Free R (LinearMap.range δ) := inferInstance
  obtain ⟨s, hs⟩ := δ.rangeRestrict.exists_rightInverse_of_surjective δ.range_rangeRestrict
  have hleft (y : LinearMap.range δ) : δ.rangeRestrict (s y) = y := LinearMap.congr_fun hs y
  let p : B →ₗ[R] C := (LinearMap.id - s.comp δ.rangeRestrict).codRestrict C (by
    intro x
    apply (hker _).mpr
    change δ.rangeRestrict (x - s (δ.rangeRestrict x)) = 0
    rw [map_sub, hleft, sub_self])
  have hp (x : C) : p x = x := by
    apply Subtype.ext
    change (x : B) - s (δ.rangeRestrict x) = x
    rw [(hker x).mp x.property, map_zero, sub_zero]
  intro f
  refine ⟨f.comp p, ?_⟩
  ext x
  change f (p x) = f x
  rw [hp]

end TraceSeat

namespace TraceSeat

theorem orbit {G B L : Type} [Group G] [Fintype G] [CommRing B] [Field L] [CharP L 3]
    (φ : B →+* L) (s : G) (h3 : s ^ 3 = 1) (hne : s ≠ 1)
    (f : G → B) (hf : ∀ g, φ (f (s * g)) = φ (f g)) : φ (∑ g, f g) = 0 := by
  classical
  have hmove (x : G) : s * x ≠ x := by
    intro h
    exact hne (mul_right_cancel (h.trans (one_mul x).symm))
  have hcyc (x : G) : s * (s * (s * x)) = x := by
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, h3, one_mul]
  have hz : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  have hs (T : Finset G) (hT : ∀ x ∈ T, s * x ∈ T) : ∑ x ∈ T, φ (f x) = 0 := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases he : T = ∅
      · rw [he, Finset.sum_empty]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      let U : Finset G := {x, s * x, s * (s * x)}
      have hU : U ⊆ T := by
        intro y hy
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx
        · exact hT _ hx
        · exact hT _ (hT _ hx)
      have hremain : ∀ y ∈ T \ U, s * y ∈ T \ U := by
        intro y hy
        obtain ⟨hyT, hyU⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hT _ hyT, ?_⟩
        intro hm
        apply hyU
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with e | e | e
        · exact Or.inr (Or.inr (mul_left_cancel (e.trans (hcyc x).symm)))
        · exact Or.inl (mul_left_cancel e)
        · exact Or.inr (Or.inl (mul_left_cancel e))
      have hx2 : x ≠ s * (s * x) := by
        intro e
        exact hmove x ((congrArg (s * ·) e).trans (hcyc x))
      have hu0 : ∑ y ∈ U, φ (f y) = 0 := by
        have h0 : x ∉ ({s * x, s * (s * x)} : Finset G) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hmove x).symm, hx2⟩
        have h1 : s * x ∉ ({s * (s * x)} : Finset G) := by
          rw [Finset.mem_singleton]
          exact (hmove _).symm
        dsimp [U]
        rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton,
          hf (s * x), hf x]
        exact (show φ (f x) + (φ (f x) + φ (f x)) = 3 * φ (f x) by ring).trans
          (by rw [hz, zero_mul])
      have hlt := Finset.sdiff_ssubset hU (show U.Nonempty from ⟨x, Finset.mem_insert_self ..⟩)
      rw [← Finset.sum_sdiff hU, ih _ hlt hremain, hu0, zero_add]
  rw [map_sum]
  exact hs Finset.univ (fun _ _ => Finset.mem_univ _)

end TraceSeat

namespace TraceSeat

theorem killed {S B D : Type} [CommRing S] [CommRing B] [CommRing D]
    [Algebra S B] [Algebra S D] (i : D →ₗ[S] B) (t : B →ₗ[S] D)
    (unit : IsUnit (2 : S)) {n : ℕ} (hc : n = 3 ∨ n = 6) (ht : ∀ x, t (i x) = n • x)
    (x : D ⧸ LinearMap.range t) : (3 : ℕ) • x = 0 := by
  have hh : n • x = 0 := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      have hm : (n : S) • x ∈ LinearMap.range t :=
        ⟨i x, by rw [ht, Nat.cast_smul_eq_nsmul]⟩
      rw [← Nat.cast_smul_eq_nsmul S, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hm
  rcases hc with rfl | rfl
  · exact hh
  · apply unit.smul_eq_zero.mp
    rw [two_smul, ← add_smul]
    exact hh

theorem full {R C D : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    [AddCommGroup D] [Module R D] (i : D →ₗ[R] C)
    (h : ∀ x : C, ∃ a : R, a ≠ 0 ∧ ∃ y : D, a • x = i y) :
    Module.finrank R (LinearMap.range i) = Module.finrank R C := by
  classical
  let b := Module.finBasis R C
  choose a ha y hy using fun j => h (b j)
  have hj : ∀ j, IsRightRegular (a j) := fun j _ _ eq => mul_right_cancel₀ (ha j) eq
  let v : Fin (Module.finrank R C) → LinearMap.range i :=
    fun j => ⟨a j • b j, y j, (hy j).symm⟩
  have hl : LinearIndependent R v := LinearIndependent.of_comp (LinearMap.range i).subtype
    (b.linearIndependent.smul_of_isRightRegular hj)
  exact le_antisymm (Submodule.finrank_le _) (by simpa using hl.fintype_card_le_finrank)

theorem quot {R B D : Type} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra R D] (C : Submodule R B)
    (i : D →ₗ[R] C) (t : B →ₗ[R] D)
    (β : B ≃ₗ[R] Module.Dual R B) (γ : D ≃ₗ[R] Module.Dual R D)
    (hpair : ∀ x y, β x (i y).val = γ (t x) y)
    (hs : Function.Surjective C.subtype.dualMap)
    (e : C ≃ₗ[R] Module.Dual R D) (f : D ≃ₗ[R] Module.Dual R C)
    (he : ∀ x, e (i x) = i.dualMap (f x)) :
    Nonempty ((D ⧸ LinearMap.range t) ≃ₗ[R] (C ⧸ LinearMap.range i)) := by
  have eq (x : B) : i.dualMap (C.subtype.dualMap (β x)) = γ (t x) :=
    LinearMap.ext (hpair x)
  refine ⟨Submodule.Quotient.equiv _ _ (γ.trans e.symm) ?_⟩
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := f.surjective (C.subtype.dualMap (β x))
    refine ⟨a, e.injective ?_⟩
    change e (i a) = e (e.symm (γ (t x)))
    rw [he, ha, eq, e.apply_symm_apply]
  · rintro _ ⟨a, rfl⟩
    obtain ⟨l, hl⟩ := hs (f a)
    obtain ⟨x, rfl⟩ := β.surjective l
    refine ⟨t x, ⟨x, rfl⟩, e.injective ?_⟩
    change e (e.symm (γ (t x))) = e (i a)
    rw [e.apply_symm_apply, he, ← hl, eq]

end TraceSeat

theorem Conjectures.LanglandsBridges.TrialityTraceDefectSaturation : (by
  classical
  exact
    ∀ (S B₀ D₀ G : Type) [CommRing S] [CommRing B₀] [CommRing D₀]
      [Algebra S B₀] [Algebra S D₀] [Group G] [Fintype G]
      (i₀ : D₀ →ₗ[S] B₀) (t₀ : B₀ →ₗ[S] D₀),
      IsUnit (2 : S) → (Fintype.card G = 3 ∨ Fintype.card G = 6) →
      (∀ x, t₀ (i₀ x) = Fintype.card G • x) →
      (∀ x : D₀ ⧸ LinearMap.range t₀, (3 : ℕ) • x = 0) ∧
      (∀ (k R B D : Type) [Field k] [CharP k 3] [CommRing R] [IsDomain R]
        [IsPrincipalIdealRing R] [Algebra k R] [CommRing B] [CommRing D]
        [Algebra R B] [Algebra R D] [Algebra k D] [IsScalarTower k R D]
        [Algebra k B] [IsScalarTower k R B]
        [Module.Free R B] [Module.Finite R B] [Module.Free R D] [Module.Finite R D]
        (ρ : G →* (B ≃ₐ[R] B)) (C : Submodule R B)
        (i : D →ₗ[R] C) (t : B →ₗ[R] D)
        (β : B ≃ₗ[R] Module.Dual R B) (γ : D ≃ₗ[R] Module.Dual R D)
        (b : B₀ →+* B) (d : D₀ →+* D),
        Function.Surjective b → Function.Surjective d →
        (∀ x, t (b x) = d (t₀ x)) →
        (∀ x : B, (x ∈ C ↔ (∀ g : G, ρ g x = x))) →
        Function.Injective i → (i 1).val = 1 →
        (∀ x : C, ∃ a : R, a ≠ 0 ∧ ∃ y : D, a • x = i y) →
        (∀ x, (i (t x)).val = ∑ g : G, ρ g x) →
        (∀ x y, β x (i y).val = γ (t x) y) →
        FiniteDimensional k (D ⧸ LinearMap.range t) →
        (∀ x : D₀, (d x ∈ LinearMap.range t ↔ ∃ z : B₀, d (x - t₀ z) = 0)) ∧
        Nonempty ((D ⧸ LinearMap.range t) ≃ₗ[R] (C ⧸ LinearMap.range i)) ∧
        Module.finrank k (D ⧸ LinearMap.range t) =
          Module.finrank k (C ⧸ LinearMap.range i) ∧
        (∀ (L : Type) [Field L] [CharP L 3] (φ : B →+* L) (s : G),
          s ^ 3 = 1 → s ≠ 1 → (∀ x : B, φ (ρ s x) = φ x) →
          0 < Module.finrank k (D ⧸ LinearMap.range t)))) := by
  classical
  intro S B₀ D₀ G _ _ _ _ _ _ _ i₀ t₀ hu hG ht₀
  refine ⟨TraceSeat.killed i₀ t₀ hu hG ht₀, ?_⟩
  intro k R B D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ C i t β γ b d hb _hd hbt hc
    hi hone hsat htr hpair hfd
  obtain ⟨e, f, he⟩ := TraceSeat.transpose i hi (TraceSeat.full i hsat)
  obtain ⟨q⟩ := TraceSeat.quot C i t β γ hpair (TraceSeat.extend ρ C hc) e f he
  refine ⟨?_, ⟨q⟩, (q.restrictScalars k).finrank_eq, ?_⟩
  · intro x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hb y
      exact ⟨z, by rw [map_sub, ← hbt, hy, sub_self]⟩
    · rintro ⟨z, hz⟩
      rw [map_sub, sub_eq_zero] at hz
      exact ⟨b z, (hbt z).trans hz.symm⟩
  · intro L _ _ φ s h3 hne hφ
    apply Module.finrank_pos_iff.mpr
    refine ⟨(LinearMap.range t).mkQ 1, 0, ?_⟩
    intro hh
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hh
    have hav := TraceSeat.orbit φ s h3 hne (fun g => ρ g x)
      (fun g => by rw [map_mul]; exact hφ (ρ g x))
    rw [← htr, hx, hone, map_one] at hav
    exact one_ne_zero hav
