import Mathlib

theorem Conjectures.LanglandsBridges.DanusStabilizerAdjointInvariants : (by
  classical
  exact
    ∀ (k Γ I : Type) [Field k] [Group Γ] [MulAction Γ I]
      (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      (ρ : Representation k Γ (∀ i, V i)) (o : I)
      (L : Submodule k (∀ i, V i)) (D : Submodule k (V o)),
      (∀ i, ∃ g : Γ, g • o = i) →
      (∀ (g : Γ) (i : I) (x y : ∀ i, V i), x i = y i → (ρ g x) (g • i) = (ρ g y) (g • i)) →
      (∀ x, x ∈ L ↔ ∀ g, ρ g x = x) →
      (∀ v, (v ∈ D) ↔ (∀ g : Γ, g • o = o → ∀ x : ∀ i, V i, x o = v → (ρ g x) o = v)) →
      ∃ e : L ≃ₗ[k] D, (∀ x, (e x).val = x.val o) ∧
        ∀ (y : ↥D) (g : Γ) (x : ∀ i, V i), x o = y.val →
          (e.symm y).val (g • o) = (ρ g x) (g • o)) := by
  classical
  intro k Γ I _ _ _ V _ _ ρ o L D ht hp hL hD
  let F : L →ₗ[k] D :=
    { toFun := fun x => ⟨x.val o,(hD _).mpr (by
        intro g hg y hy
        have e := hp g o y x.val hy
        rw [hg,(hL _).mp x.property g] at e
        exact e)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext i
    obtain ⟨g,rfl⟩ := ht i
    have e := hp g o x.val y.val (congrArg Subtype.val h)
    rwa [(hL _).mp x.property g,(hL _).mp y.property g] at e
  have hs : Function.Surjective F := by
    intro y
    have ht' := ht
    choose a ha using ht'
    let x : ∀ i, V i := Pi.single o y.val
    have hx : x o = y.val := by simp [x]
    let z := fun i => ρ (a i) x i
    have he (g : Γ) : z (g • o) = ρ g x (g • o) := by
      let u := g⁻¹ * a (g • o)
      have hu : u • o = o := by simp [u,mul_smul,ha]
      have e := hp g o (ρ u x) x (((hD _).mp y.property u hu x hx).trans hx.symm)
      rw [← Module.End.mul_apply,← map_mul,show g * u = a (g • o) by simp [u]] at e
      exact e
    have hz : z ∈ L := by
      apply (hL _).mpr
      intro g
      funext i
      have hex : ∃ h : Γ, (g*h) • o = i := by
        obtain ⟨h,hh⟩ := ht (g⁻¹ • i)
        exact ⟨h,by rw [mul_smul,hh,smul_inv_smul]⟩
      obtain ⟨h,rfl⟩ := hex
      rw [he (g*h),mul_smul]
      simpa only [← Module.End.mul_apply,← map_mul] using hp g (h • o) z (ρ h x) (he h)
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    change z o = y.val
    have e := he 1
    rw [map_one,Module.End.one_apply,one_smul] at e
    exact e.trans hx
  let e := LinearEquiv.ofBijective F ⟨hi,hs⟩
  refine ⟨e,fun _ => rfl,?_⟩
  intro y g x hx
  have h : (e.symm y).val o = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have h' := hp g o (e.symm y).val x (h.trans hx.symm)
  rwa [(hL _).mp (e.symm y).property g] at h'
