import Mathlib

theorem Conjectures.LanglandsBridges.DanusFilteredSimpleDetector : (by
  classical
  exact
    ∀ (R M S : Type) [Ring R] [AddCommGroup M] [Module R M]
      [AddCommGroup S] [Module R S] [IsSimpleModule R S]
      (F : ℕ → Submodule R M) (n : ℕ) (P : Submodule R M) (q : P →ₗ[R] S),
      Monotone F → F 0 = ⊥ → F n = ⊤ → Function.Surjective q →
      ∃ i < n, ∃ U : Submodule R (F (i+1) ⧸ (F i).comap (F (i+1)).subtype),
        ∃ t : U →ₗ[R] S, Function.Surjective t) := by
  classical
  intro R M S _ _ _ _ _ _ F n P q _ h0 hn hq
  have := IsSimpleModule.nontrivial R S
  let D (k : ℕ) := ∃ x : P, (x : M) ∈ F k ∧ q x ≠ 0
  have hDn : D n := by
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨x, hx⟩ := hq s
    exact ⟨x, by rw [hn]; exact Submodule.mem_top, hx ▸ hs⟩
  have hD : ∃ k, D k := ⟨n, hDn⟩
  have hpos : Nat.find hD ≠ 0 := by
    intro he
    have hh : D 0 := he ▸ Nat.find_spec hD
    obtain ⟨x, hx, hne⟩ := hh
    rw [h0, Submodule.mem_bot] at hx
    have hx' : x = 0 := Subtype.ext hx
    exact hne (hx' ▸ q.map_zero)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hlow : ¬ D i := Nat.find_min hD (by rw [hi]; exact Nat.lt_succ_self _)
  have hhigh : D i.succ := hi ▸ Nat.find_spec hD
  have hib : i < n := by
    have hb := Nat.find_min' hD hDn
    rw [hi] at hb
    exact hb
  let A := (F (i+1)).comap P.subtype
  let B := (F i).comap (F (i+1)).subtype
  let j : A →ₗ[R] F (i+1) :=
    (P.subtype.comp A.subtype).codRestrict _ (fun x => x.property)
  let f := B.mkQ.comp j
  let g := q.comp A.subtype
  have hg : g ≠ 0 := by
    obtain ⟨x, hx, hne⟩ := hhigh
    intro he
    exact hne (LinearMap.congr_fun he ⟨x, hx⟩)
  have hker : f.ker ≤ g.ker := by
    intro x hx
    have hx' : j x ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hx
    exact LinearMap.mem_ker.mpr (by
      by_contra hne
      exact hlow ⟨x.val, hx', hne⟩)
  let t := f.ker.liftQ g hker
  have ht : Function.Surjective t := by
    intro s
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_ne_zero hg s
    exact ⟨Submodule.Quotient.mk x, hx⟩
  exact ⟨i, hib, f.range, t.comp f.quotKerEquivRange.symm.toLinearMap,
    ht.comp f.quotKerEquivRange.symm.surjective⟩
