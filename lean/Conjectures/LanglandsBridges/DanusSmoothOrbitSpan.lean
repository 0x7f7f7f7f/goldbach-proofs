import Mathlib

theorem Conjectures.LanglandsBridges.DanusSmoothOrbitSpan : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (s : V) (J : Subgroup G),
      IsOpen (J : Set G) → (∀ j ∈ J, ρ j s = s) →
      let U := Submodule.span ℂ (Set.range (fun g => ρ g s))
      (∀ x ∈ U, ∀ g, ρ g x ∈ U) ∧
      (∀ x ∈ U, IsLocallyConstant (fun g => ρ g x)) ∧
      ∀ x ∈ U, ∃ S : Finset G,
        ∀ h : G, (∀ g ∈ S, g⁻¹ * h * g ∈ J) → ρ h x = x) := by
  intro G V _ _ _ _ _ ρ s J hJ hsJ U
  classical
  have hmul : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x; rw [map_mul, Module.End.mul_apply]
  have hstab : ∀ x ∈ U, ∀ g, ρ g x ∈ U := by
    intro x hx g
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact Submodule.subset_span ⟨g * a, hmul g a s⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact U.smul_mem c ha
  have hfix : ∀ x ∈ U, ∃ S : Finset G, ∀ h : G, (∀ g ∈ S, g⁻¹ * h * g ∈ J) → ρ h x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      refine ⟨{a}, fun h hh => ?_⟩
      have := hsJ _ (hh a (Finset.mem_singleton_self a))
      have e : h * a = a * (a⁻¹ * h * a) := by group
      simp only
      rw [← hmul, e, hmul, this]
    | zero => exact ⟨∅, fun h _ => map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨S1, h1⟩ := ha
      obtain ⟨S2, h2⟩ := hb
      refine ⟨S1 ∪ S2, fun h hh => ?_⟩
      rw [map_add, h1 h fun g hg => hh g (Finset.mem_union_left _ hg),
        h2 h fun g hg => hh g (Finset.mem_union_right _ hg)]
    | smul c a _ ha =>
      obtain ⟨S1, h1⟩ := ha
      exact ⟨S1, fun h hh => by rw [map_smul, h1 h hh]⟩
  refine ⟨hstab, fun x hx => ?_, hfix⟩
  obtain ⟨S, hS⟩ := hfix x hx
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen : IsOpen {h : G | ∀ a ∈ S, a⁻¹ * (g⁻¹ * h) * a ∈ J} := by
    have : {h : G | ∀ a ∈ S, a⁻¹ * (g⁻¹ * h) * a ∈ J} =
        ⋂ a ∈ S, (fun h => a⁻¹ * (g⁻¹ * h) * a) ⁻¹' (J : Set G) := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun a _ => hJ.preimage (by fun_prop)
  have hmem : g ∈ {h : G | ∀ a ∈ S, a⁻¹ * (g⁻¹ * h) * a ∈ J} := by
    intro a _; simp
  filter_upwards [hopen.mem_nhds hmem] with h hh
  have := hS _ hh
  calc ρ h x = ρ g (ρ (g⁻¹ * h) x) := by rw [← hmul, mul_inv_cancel_left]
    _ = ρ g x := by rw [this]
