import Mathlib

theorem Conjectures.LanglandsBridges.DanusSmoothSimpleImage : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (s : V) (J : Subgroup G) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let U := Submodule.span ℂ (Set.range (fun a => ρ a s))
      s ≠ 0 → (∀ j ∈ J, ρ j s = s) →
      (∀ i, ∑ l, w i l • ρ (g i l) s = c i • s) →
      (∀ x ∈ U, IsLocallyConstant (fun a => ρ a x)) →
      (∀ x ∈ U, ∀ a, ρ a x ∈ U) →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = ρ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        ∀ i, ∑ l, w i l • π (g i l) v = c i • v) := by
  classical
  intro G V I _ _ _ _ _ ρ s J n g w c
  intro U hs hj he smooth stable
  have hsu : s ∈ U := Submodule.subset_span ⟨1, by simp⟩
  let t : U := ⟨s, hsu⟩
  let R : G → Module.End ℂ U := fun a =>
    (ρ a).restrict (p := U) (q := U) (fun x hx => stable x hx a)
  have rv (a : G) (x : U) : (R a x).val = ρ a x.val := rfl
  let D : Set (Submodule ℂ U) :=
    {M | t ∉ M ∧ ∀ (a : G) (x : U), x ∈ M → R a x ∈ M}
  have bot : (⊥ : Submodule ℂ U) ∈ D := by
    refine ⟨fun h => hs (congrArg Subtype.val (show t = 0 by simpa using h)), ?_⟩
    intro a x hx
    rw [show x = 0 by simpa using hx, map_zero]
    exact Submodule.zero_mem _
  have ex : ∃ M, Maximal (fun N => N ∈ D) M := by
    apply zorn_le₀ D
    intro C hC ch
    by_cases h : C.Nonempty
    · refine ⟨sSup C, ⟨?_, ?_⟩, fun _ hn => le_sSup hn⟩
      · intro ht
        obtain ⟨M, hm, ht'⟩ := (Submodule.mem_sSup_of_directed h ch.directedOn).mp ht
        exact (hC hm).1 ht'
      · intro a x hx
        obtain ⟨M, hm, hx'⟩ := (Submodule.mem_sSup_of_directed h ch.directedOn).mp hx
        exact (le_sSup hm : M ≤ sSup C) ((hC hm).2 a x hx')
    · exact ⟨⊥, bot, fun N hn => (h ⟨N, hn⟩).elim⟩
  obtain ⟨M, hM, maximal⟩ := ex
  change M ∈ D at hM
  let q := M.mkQ
  have surj : Function.Surjective q := M.mkQ_surjective
  have ker (x : U) : q x = 0 ↔ x ∈ M := Submodule.Quotient.mk_eq_zero M
  let A (a : G) : Module.End ℂ (↥U ⧸ M) :=
    M.mapQ M (R a) (fun {x} hx => hM.2 a x hx)
  have app (a : G) (x : U) : A a (q x) = q (R a x) := rfl
  let π : Representation ℂ G (↥U ⧸ M) := {
    toFun := A
    map_one' := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := surj y
      rw [app, one_apply_eq_self]
      exact congrArg q (Subtype.ext (by rw [rv, map_one, one_apply_eq_self]))
    map_mul' := by
      intro a b
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := surj y
      rw [app, mul_apply_eq_comp, app, app]
      exact congrArg q (Subtype.ext (by rw [rv, rv, rv, map_mul, mul_apply_eq_comp])) }
  have eqv (a : G) (x : U) : π a (q x) = q (R a x) := app a x
  refine ⟨↥U ⧸ M, inferInstance, inferInstance, π, q, q t, surj, ?_, ⟨t, rfl, rfl⟩,
    fun h => hM.1 ((ker t).mp h), ?_, ?_, ?_, ?_⟩
  · intro a x y hy
    rw [eqv]
    exact congrArg q (Subtype.ext hy)
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (smooth x x.property) a] with b hb
    exact (eqv b x).trans ((congrArg q (Subtype.ext hb)).trans (eqv a x).symm)
  · intro v hv
    let P := Submodule.span ℂ (Set.range (fun a => π a v))
    have inv (a : G) : P ≤ P.comap (π a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨a*b, by simp [mul_apply_eq_comp]⟩
    let N := P.comap q
    have hN (a : G) (x : U) (hx : x ∈ N) : R a x ∈ N := by
      change q (R a x) ∈ P
      rw [← eqv]
      exact inv a hx
    have ht : t ∈ N := by
      by_contra bad
      have le : M ≤ N := by
        intro x hx
        change q x ∈ P
        rw [(ker x).mpr hx]
        exact P.zero_mem
      have back : N ≤ M := maximal (show N ∈ D from ⟨bad, hN⟩) le
      obtain ⟨x, rfl⟩ := surj v
      apply hv
      apply (ker x).mpr
      apply back
      change q x ∈ P
      exact Submodule.subset_span ⟨1, by simp⟩
    have allU : U ≤ N.map U.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact ⟨R a t, hN a t ht, rfl⟩
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := surj y
    obtain ⟨z, hz, heq⟩ := allU x.property
    have hzx : z = x := Subtype.ext heq
    subst z
    exact hz
  · intro j hj'
    rw [eqv]
    exact congrArg q (Subtype.ext (hj j hj'))
  · intro i
    have e : ∑ l, w i l • R (g i l) t = c i • t := by
      apply U.subtype_injective
      rw [map_sum, map_smul]
      simp only [map_smul]
      exact he i
    have h := congrArg q e
    rw [map_sum, map_smul] at h
    simp only [map_smul] at h
    simp only [eqv]
    exact h
