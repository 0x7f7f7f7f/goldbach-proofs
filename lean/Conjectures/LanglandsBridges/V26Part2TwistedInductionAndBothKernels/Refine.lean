import Mathlib

/-! Compact representatives for B acting on H, with small transition elements.
Use one center per double coset B x J. A locally constant left translation
moves the given representatives into the corresponding right J-cosets. -/
namespace TJ.Ext

open Filter Topology

variable {G : Type} [Group G]

private def doubleRel (B J : Subgroup G) (C : Set G) : Setoid C where
  r x y := ∃ b ∈ B, x.val⁻¹ * b * y.val ∈ J
  iseqv := by
    constructor
    · intro x
      exact ⟨1, B.one_mem, by simp⟩
    · intro x y h
      obtain ⟨b, hb, h⟩ := h
      refine ⟨b⁻¹, B.inv_mem hb, ?_⟩
      rwa [show y.val⁻¹ * b⁻¹ * x.val = (x.val⁻¹ * b * y.val)⁻¹ by group,
        J.inv_mem_iff]
    · intro x y z h k
      obtain ⟨b, hb, h⟩ := h
      obtain ⟨c, hc, k⟩ := k
      refine ⟨b*c, B.mul_mem hb hc, ?_⟩
      rw [show x.val⁻¹ * (b*c) * z.val = (x.val⁻¹ * b * y.val) * (y.val⁻¹ * c * z.val) by group]
      exact J.mul_mem h k

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem uniform_conjugation {C U : Set G} (hc : IsCompact C) (hu : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ j in 𝓝 (1 : G), ∀ d ∈ C, d*j*d⁻¹ ∈ U := by
  let f := fun z : G × G => z.1 * z.2 * z.1⁻¹
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have h : C ×ˢ ({1} : Set G) ⊆ f ⁻¹' interior U := by
    rintro ⟨d, j⟩ ⟨_, hj⟩
    change j = 1 at hj
    subst j
    simpa only [Set.mem_preimage, f, mul_one, mul_inv_cancel] using
      (mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨A, V, _, hv, hA, hV, he⟩ := generalized_tube_lemma hc isCompact_singleton
    (isOpen_interior.preimage hf) h
  filter_upwards [hv.eventually_mem (hV (Set.mem_singleton _))] with j hj
  intro d hd
  have hh : (d,j) ∈ A ×ˢ V := ⟨hA hd, hj⟩
  exact interior_subset (he hh)

private theorem move_into_boxes (B J : Subgroup G) (C : Set G) (hJ : IsOpen (J : Set G)) :
    ∃ β : C → G, Continuous β ∧ (∀ x, β x ∈ B) ∧
      ∀ x y : C, x.val * y.val⁻¹ ∈ B → ∃ c ∈ C,
        c⁻¹ * (β x * x.val) ∈ J ∧ c⁻¹ * (β y * y.val) ∈ J := by
  classical
  let π := Quotient.mk (doubleRel B J C)
  let center := fun x : C => (π x).out
  have eq (x y : C) (b : G) (hb : b ∈ B) (h : x.val⁻¹*b*y.val ∈ J) :
      center x = center y := by
    have e : π x = π y := Quotient.sound ⟨b, hb, h⟩
    exact congrArg Quotient.out e
  let moves := fun x : C => {b : G | b ∈ B ∧ (center x).val⁻¹ * b * x.val ∈ J}
  have hn (x : C) : (moves x).Nonempty := Quotient.exact (Quotient.out_eq (π x))
  let pick := fun s : Set G => if h : s.Nonempty then h.some else 1
  let β := fun x => pick (moves x)
  have hm (x : C) : β x ∈ moves x := by
    simp only [β, pick, dite_eq_left (hn x)]
    exact (hn x).some_mem
  have incl (x y : C) (h : x.val⁻¹ * y.val ∈ J) : moves x ⊆ moves y := by
    have he := eq x y 1 B.one_mem (by simpa only [mul_one] using h)
    intro b hb
    refine ⟨hb.1, ?_⟩
    rw [← he, show (center x).val⁻¹ * b * y.val =
        ((center x).val⁻¹ * b * x.val) * (x.val⁻¹ * y.val) by group]
    exact J.mul_mem hb.2 h
  have hβ : Continuous β := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine ContinuousAt.congr (f := fun _ => β x) continuousAt_const ?_
    have hc : Continuous (fun y : C => x.val⁻¹ * y.val) :=
      continuous_const.mul continuous_subtype_val
    have h₁ : x.val⁻¹ * x.val ∈ (J : Set G) := by simp
    filter_upwards [(hc.tendsto x).eventually (hJ.eventually_mem h₁)] with y hy
    have hy' : y.val⁻¹ * x.val ∈ J := by simpa only [mul_inv_rev, inv_inv] using J.inv_mem hy
    exact congrArg pick (Set.Subset.antisymm (incl x y hy) (incl y x hy'))
  refine ⟨β, hβ, fun x => (hm x).1, ?_⟩
  intro x y h
  have he := eq x y _ h (by group; exact J.one_mem)
  refine ⟨(center x).val, (center x).property, ?_, ?_⟩
  · rw [← mul_assoc]
    exact (hm x).2
  · rw [he, ← mul_assoc]
    exact (hm y).2

/-- No closedness assumption on B or H is needed. -/
theorem refine_reps (H B : Subgroup G) (hBH : B ≤ H) (D₀ : Set G)
    (hc : IsCompact D₀) (hs : D₀ ⊆ H)
    (hcov : ∀ h ∈ H, ∃ b ∈ B, ∃ d ∈ D₀, h=b*d)
    (hb : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧
      IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    (U : Set G) (hu : U ∈ 𝓝 (1:G)) :
    ∃ D : Set G, IsCompact D ∧ D ⊆ H ∧ (∀ h ∈ H, ∃ b ∈ B, ∃ d ∈ D, h=b*d) ∧
      ∀ d ∈ D, ∀ d' ∈ D, d*d'⁻¹ ∈ B → d*d'⁻¹ ∈ U := by
  obtain ⟨J, ho, _, hJ⟩ := hb _ (uniform_conjugation hc hu)
  obtain ⟨β, hβ, hm, hsmall⟩ := move_into_boxes B J D₀ ho
  let f := fun x : D₀ => β x * x.val
  have hf : Continuous f := hβ.mul continuous_subtype_val
  have : CompactSpace D₀ := isCompact_iff_compactSpace.mp hc
  refine ⟨Set.range f, isCompact_range hf, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact H.mul_mem (hBH (hm x)) (hs x.property)
  · intro h hh
    obtain ⟨b, hb', d, hd, rfl⟩ := hcov h hh
    let x : D₀ := ⟨d, hd⟩
    refine ⟨b * (β x)⁻¹, B.mul_mem hb' (B.inv_mem (hm x)), f x, ⟨x, rfl⟩, ?_⟩
    change b * x.val = b * (β x)⁻¹ * (β x * x.val)
    group
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    have hxy : x.val * y.val⁻¹ ∈ B := by
      rw [show x.val * y.val⁻¹ = (β x)⁻¹ * (f x * (f y)⁻¹) * β y by unfold f; group]
      exact B.mul_mem (B.mul_mem (B.inv_mem (hm x)) h) (hm y)
    obtain ⟨c, hcd, hx, hy⟩ := hsmall x y hxy
    have hmem : (c⁻¹ * f x) * (c⁻¹ * f y)⁻¹ ∈ J := J.mul_mem hx (J.inv_mem hy)
    rw [show f x * (f y)⁻¹ = c * ((c⁻¹ * f x) * (c⁻¹ * f y)⁻¹) * c⁻¹ by group]
    exact hJ hmem c hcd

end TJ.Ext
