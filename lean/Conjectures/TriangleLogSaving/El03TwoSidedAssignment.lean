import Mathlib

theorem exists_injOn_of_card_le' {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : A.card ≤ B.card) :
    ∃ f : α → α, Set.InjOn f A ∧ Set.MapsTo f A B := by
  classical
  let φ : A → B := fun a =>
    B.equivFin.symm (Fin.castLE h (A.equivFin a))
  have hφ : Function.Injective φ := by
    intro a₁ a₂ hEq
    apply A.equivFin.injective
    apply Fin.castLE_injective h
    apply B.equivFin.symm.injective
    exact hEq
  refine ⟨fun e => if he : e ∈ A then (φ ⟨e, he⟩ : α) else e, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have he₁' : e₁ ∈ A := he₁
    have he₂' : e₂ ∈ A := he₂
    dsimp only at hEq
    rw [dif_pos he₁', dif_pos he₂'] at hEq
    have := hφ (a₁ := ⟨e₁, he₁'⟩) (a₂ := ⟨e₂, he₂'⟩) (Subtype.ext hEq)
    exact Subtype.ext_iff.mp this
  · intro e he
    have he' : e ∈ A := he
    dsimp only
    rw [dif_pos he']
    exact (φ ⟨e, he'⟩).2

theorem fiber_assignment {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X Pn : Finset α) (sr : α → β)
    (h : ∀ x : β, (X.filter fun e => sr e = x).card ≤
      (Pn.filter fun e => sr e = x).card) :
    ∃ f : α → α, Set.InjOn f X ∧ ∀ e ∈ X, f e ∈ Pn ∧ sr (f e) = sr e := by
  have key : ∀ x : β, ∃ g : α → α,
      Set.InjOn g (X.filter fun e => sr e = x) ∧
      ∀ e ∈ X.filter (fun e => sr e = x),
        g e ∈ Pn.filter (fun e => sr e = x) := by
    intro x
    obtain ⟨g, hg_inj, hg_maps⟩ := exists_injOn_of_card_le' (h x)
    exact ⟨g, hg_inj, fun e he => hg_maps he⟩
  choose g hg_inj hg_mem using key
  have hmem : ∀ e ∈ X, g (sr e) e ∈ Pn ∧ sr (g (sr e) e) = sr e := by
    intro e he
    have h1 : e ∈ X.filter (fun e' => sr e' = sr e) :=
      Finset.mem_filter.mpr ⟨he, rfl⟩
    have h2 := hg_mem (sr e) e h1
    rw [Finset.mem_filter] at h2
    exact h2
  refine ⟨fun e => g (sr e) e, ?_, fun e he => hmem e he⟩
  intro e₁ he₁ e₂ he₂ hEq
  have hsr : sr e₁ = sr e₂ := by
    have h3 := congrArg sr hEq
    rw [(hmem e₁ he₁).2, (hmem e₂ he₂).2] at h3
    exact h3
  have h1 : e₁ ∈ X.filter (fun e' => sr e' = sr e₁) :=
    Finset.mem_filter.mpr ⟨he₁, rfl⟩
  have h2 : e₂ ∈ X.filter (fun e' => sr e' = sr e₁) :=
    Finset.mem_filter.mpr ⟨he₂, hsr.symm⟩
  apply hg_inj (sr e₁) h1 h2
  change g (sr e₁) e₁ = g (sr e₂) e₂ at hEq
  rw [← hsr] at hEq
  exact hEq

theorem two_sided_assignment {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (X Pn Np : Finset α) (sr : α → β) (sc : α → γ)
    (hrow : ∀ x : β, (X.filter fun e => sr e = x).card ≤
      (Pn.filter fun e => sr e = x).card)
    (hcol : ∀ y : γ, (X.filter fun e => sc e = y).card ≤
      (Np.filter fun e => sc e = y).card) :
    ∃ f g : α → α, Set.InjOn f X ∧ Set.InjOn g X ∧
      ∀ e ∈ X, f e ∈ Pn ∧ sr (f e) = sr e ∧ g e ∈ Np ∧ sc (g e) = sc e := by
  obtain ⟨f, hf_inj, hf⟩ := fiber_assignment X Pn sr hrow
  obtain ⟨g, hg_inj, hg⟩ := fiber_assignment X Np sc hcol
  exact ⟨f, g, hf_inj, hg_inj, fun e he =>
    ⟨(hf e he).1, (hf e he).2, (hg e he).1, (hg e he).2⟩⟩


theorem Conjectures.TriangleLogSaving.El03TwoSidedAssignment : (∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (X Pn Np : Finset α) (sr : α → β) (sc : α → γ), (∀ x : β, (X.filter fun e => sr e = x).card ≤ (Pn.filter fun e => sr e = x).card) → (∀ y : γ, (X.filter fun e => sc e = y).card ≤ (Np.filter fun e => sc e = y).card) → ∃ f g : α → α, Set.InjOn f X ∧ Set.InjOn g X ∧ ∀ e ∈ X, f e ∈ Pn ∧ sr (f e) = sr e ∧ g e ∈ Np ∧ sc (g e) = sc e) := by
  exact two_sided_assignment
