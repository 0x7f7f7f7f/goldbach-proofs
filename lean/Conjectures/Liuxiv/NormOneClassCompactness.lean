import Mathlib

theorem Conjectures.Liuxiv.NormOneClassCompactness : (∀ (A B : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (Γ D : Subgroup A) (Δ : Subgroup B) [DiscreteTopology Δ]
    (N : A →* B) (C : Set A),
  Continuous N → IsClosed (Γ : Set A) → IsClosed (Δ : Set B) →
  N.ker ≤ D → Γ ≤ D → IsCompact C → C ⊆ D →
  (∀ a ∈ D, ∃ γ ∈ Γ, a / γ ∈ C) →
  ∀ h : Γ ≤ Δ.comap N,
    let Q := N.ker ⧸ Γ.subgroupOf N.ker
    let f := QuotientGroup.map Γ Δ N h
    (∃ S : Set N.ker, IsCompact S ∧ ∀ a : N.ker,
      ∃ γ : Γ.subgroupOf N.ker, a / γ.val ∈ S) ∧
    CompactSpace Q ∧
    (N.range ⊓ Δ ≤ Γ.map N ↔
      ∃ e : Q ≃ₜ f.ker, (∀ x y, e (x*y) = e x * e y) ∧
        ∀ a : N.ker, (e (QuotientGroup.mk a)).val = QuotientGroup.mk a.val)) := by
  intro A B _ _ _ _ _ _ _ _ Γ D Δ _ N C hNcont hΓclosed hΔclosed hkerD _ hC _ hcov h Q f
  classical
  have hKΔ_compact : IsCompact ((Subtype.val : Δ → B) ⁻¹' (N '' C)) :=
    hΔclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.image hNcont)
  have hKΔ_fin : ((Subtype.val : Δ → B) ⁻¹' (N '' C)).Finite :=
    hKΔ_compact.finite_of_discrete
  let K₀ : Set Δ := {δ : Δ | δ.val ∈ N '' C ∧ ∃ γ ∈ Γ, N γ = δ.val}
  have hK₀_fin : K₀.Finite := hKΔ_fin.subset fun _ hδ => hδ.1
  let γOf : Δ → A := fun δ =>
    if hδ : ∃ γ ∈ Γ, N γ = δ.val then hδ.choose else 1
  let F₀ : Set A := γOf '' K₀
  have hF₀_fin : F₀.Finite := hK₀_fin.image γOf
  let T : Set A := ⋃ γ ∈ F₀, (fun c => c / γ) '' C
  have hT_compact : IsCompact T :=
    hF₀_fin.isCompact_biUnion fun γ _ => hC.image (continuous_id.div_const γ)
  have hker_closed : IsClosed (N.ker : Set A) :=
    isClosed_eq hNcont continuous_const
  let S : Set N.ker := (Subtype.val : N.ker → A) ⁻¹' T
  have hS_compact : IsCompact S :=
    hker_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hT_compact
  have hScov : ∀ a : N.ker, ∃ γ : Γ.subgroupOf N.ker, a / γ.val ∈ S := by
    intro a
    obtain ⟨γ, hγΓ, hcC⟩ := hcov a.val (hkerD a.2)
    have hNc : N (a.val / γ) = (N γ)⁻¹ := by
      simp [map_div, show N a.val = 1 from a.2]
    have hNcΔ : N (a.val / γ) ∈ Δ := by
      rw [hNc]; exact Δ.inv_mem (h hγΓ)
    let δ : Δ := ⟨N (a.val / γ), hNcΔ⟩
    have hδ_ex : ∃ g ∈ Γ, N g = δ.val :=
      ⟨γ⁻¹, Γ.inv_mem hγΓ, by simp [δ, map_inv, hNc]⟩
    have hδK₀ : δ ∈ K₀ := ⟨⟨a.val / γ, hcC, rfl⟩, hδ_ex⟩
    let γ₀ : A := γOf δ
    have hγ₀F₀ : γ₀ ∈ F₀ := ⟨δ, hδK₀, rfl⟩
    have hγ₀Γ : γ₀ ∈ Γ := by
      dsimp [γ₀, γOf]; rw [dite_eq_left hδ_ex]; exact hδ_ex.choose_spec.1
    have hNγ₀ : N γ₀ = N (a.val / γ) := by
      dsimp [γ₀, γOf]; rw [dite_eq_left hδ_ex]; exact hδ_ex.choose_spec.2
    have hgg_ker : γ * γ₀ ∈ N.ker := by
      show N (γ * γ₀) = 1
      rw [map_mul, hNγ₀, hNc, mul_inv_cancel]
    refine ⟨⟨⟨γ * γ₀, hgg_ker⟩, Γ.mul_mem hγΓ hγ₀Γ⟩, ?_⟩
    exact Set.mem_biUnion hγ₀F₀ ⟨a.val / γ, hcC, by simp [div_div]⟩
  have hQ_compact : CompactSpace Q := by
    refine ⟨?_⟩
    have himg : (QuotientGroup.mk : N.ker → Q) '' S = Set.univ := by
      ext x
      constructor
      · intro _; trivial
      · intro _
        induction x using QuotientGroup.induction_on with
        | H a =>
          obtain ⟨γ, hγS⟩ := hScov a
          refine ⟨a / γ.val, hγS, ?_⟩
          rw [QuotientGroup.eq]
          rw [inv_div, div_mul_cancel]
          exact γ.2
    rw [← himg]
    exact hS_compact.image continuous_quot_mk
  refine ⟨⟨S, hS_compact, hScov⟩, hQ_compact, ?_⟩
  constructor
  · intro hle
    let φ₀ : N.ker →* f.ker :=
      { toFun := fun a => ⟨QuotientGroup.mk a.val, by
          show f (QuotientGroup.mk a.val) = 1
          change (QuotientGroup.mk (N a.val) : B ⧸ Δ) = 1
          rw [show N a.val = 1 from a.2]
          exact QuotientGroup.mk_one Δ⟩
        map_one' := by ext; rfl
        map_mul' := fun _ _ => by ext; rfl }
    have hφ₀_ker : Γ.subgroupOf N.ker ≤ φ₀.ker := by
      intro a ha
      ext
      exact (QuotientGroup.eq_one_iff a.val).mpr ha
    let φ : Q →* f.ker := QuotientGroup.lift (Γ.subgroupOf N.ker) φ₀ hφ₀_ker
    have hφ_cont : Continuous φ := by
      apply Continuous.quotient_lift
      exact (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      induction x using QuotientGroup.induction_on with
      | H a =>
        have h1 : (QuotientGroup.mk a.val : A ⧸ Γ) = 1 := congr_arg Subtype.val hx
        exact (QuotientGroup.eq_one_iff a).mpr ((QuotientGroup.eq_one_iff a.val).mp h1)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      induction y using QuotientGroup.induction_on with
      | H a =>
        have hNaΔ : N a ∈ Δ := (QuotientGroup.eq_one_iff (N a)).mp hy
        obtain ⟨γ, hγΓ, hNγ⟩ := hle ⟨⟨a, rfl⟩, hNaΔ⟩
        let a₀ : N.ker := ⟨a / γ, by show N (a / γ) = 1; simp [map_div, hNγ]⟩
        refine ⟨QuotientGroup.mk a₀, ?_⟩
        ext
        show (QuotientGroup.mk (a / γ) : A ⧸ Γ) = QuotientGroup.mk a
        rw [QuotientGroup.eq]
        rw [inv_div, div_mul_cancel]
        exact hγΓ
    have : IsClosed (Γ : Set A) := hΓclosed
    let e : Q ≃ₜ f.ker :=
      hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    exact ⟨e, fun x y => φ.map_mul x y, fun _ => rfl⟩
  · rintro ⟨e, _, he⟩ b ⟨⟨a, rfl⟩, hbΔ⟩
    have ha_ker : (QuotientGroup.mk a : A ⧸ Γ) ∈ f.ker := by
      show f (QuotientGroup.mk a) = 1
      change (QuotientGroup.mk (N a) : B ⧸ Δ) = 1
      exact (QuotientGroup.eq_one_iff (N a)).mpr hbΔ
    obtain ⟨x, hx⟩ := e.surjective ⟨QuotientGroup.mk a, ha_ker⟩
    induction x using QuotientGroup.induction_on with
    | H a₀ =>
      have hmk : (QuotientGroup.mk a₀.val : A ⧸ Γ) = QuotientGroup.mk a := by
        simpa [hx] using (he a₀).symm
      have hmem : a₀.val⁻¹ * a ∈ Γ := QuotientGroup.eq.mp hmk
      refine ⟨a₀.val⁻¹ * a, hmem, ?_⟩
      simp [map_mul, map_inv, show N a₀.val = 1 from a₀.2]
