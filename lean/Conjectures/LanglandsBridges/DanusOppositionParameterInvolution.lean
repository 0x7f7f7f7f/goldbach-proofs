import Mathlib

theorem Conjectures.LanglandsBridges.DanusOppositionParameterInvolution : (by
  classical
  exact
    ∀ (G D W : Type) [Group G] [Group D] [Group W] (α : D →* MulAut G)
      (θ : MulAut G) (ρ : W →* SemidirectProduct G D α),
      Function.Involutive θ → (∀ d x, θ (α d x) = α d (θ x)) →
      let C := fun r : W →* SemidirectProduct G D α =>
        {g : G | ∀ w, Commute (SemidirectProduct.inl g) (r w)}
      ∃ a : MulAut (SemidirectProduct G D α),
        Function.Involutive a ∧ (∀ x d, a ⟨x,d⟩ = ⟨θ x,d⟩) ∧
        let τ := a.toMonoidHom.comp ρ
        C τ = θ '' C ρ ∧ (a.toMonoidHom.comp τ = ρ) ∧
        ∀ w, (τ w).right = (ρ w).right ∧ (τ w = 1 ↔ ρ w = 1)) := by
  intro G D W _ _ _ α θ ρ hθ hα C
  let a : MulAut (SemidirectProduct G D α) := {
    toFun := fun x => ⟨θ x.left,x.right⟩
    invFun := fun x => ⟨θ x.left,x.right⟩
    left_inv := by rintro ⟨x,d⟩; simp [hθ x]
    right_inv := by rintro ⟨x,d⟩; simp [hθ x]
    map_mul' := by rintro ⟨x,d⟩ ⟨y,e⟩; ext <;> simp [hα] }
  have ha : Function.Involutive a := a.left_inv
  refine ⟨a,ha,fun _ _ => rfl,?_⟩
  let τ := a.toMonoidHom.comp ρ
  have h (g : G) : θ g ∈ C τ ↔ g ∈ C ρ := by
    constructor
    · intro H w
      change _ * _ = _ * _
      apply a.injective
      rw [map_mul,map_mul]
      exact H w
    · intro H w
      exact (H w).map a
  refine ⟨?_,MonoidHom.ext (fun w => ha (ρ w)),fun w => ⟨rfl,a.map_eq_one_iff⟩⟩
  ext x
  obtain ⟨g,rfl⟩ := θ.surjective x
  rw [h]
  constructor
  · exact fun hg => ⟨g,hg,rfl⟩
  · rintro ⟨y,hy,he⟩
    rwa [← θ.injective he]
