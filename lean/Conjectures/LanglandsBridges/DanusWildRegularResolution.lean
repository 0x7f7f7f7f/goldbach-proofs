import Mathlib

theorem Conjectures.LanglandsBridges.DanusWildRegularResolution : (by
  classical
  exact
    ∀ (n : ℕ) (Δ P : Type) [Group Δ] [Fintype Δ] [AddCommGroup P]
      [Module (ZMod n) P] [Finite P] (ρ : Representation (ZMod n) Δ P),
      ∃ (a : ℕ) (q : (Δ → Fin a → ZMod n) →ₗ[ZMod n] P),
        Function.Surjective q ∧
        (∀ g : Δ, ∀ x, q (fun h => x (g⁻¹*h)) = ρ g (q x)) ∧
        ∀ (c : Δ → Δ → Fin a → ZMod n),
          (∀ g h t, c (g*h) t = c g t + c h (g⁻¹*t)) →
          ∃ b : Δ → Fin a → ZMod n, ∀ g t, c g t = b t - b (g⁻¹*t)) := by
  classical
  intro n Δ P _ _ _ _ _ ρ
  letI := Fintype.ofFinite P
  let a := Fintype.card P
  let v := (Fintype.equivFin P).symm
  let q : (Δ → Fin a → ZMod n) →ₗ[ZMod n] P := {
    toFun := fun x => ∑ h : Δ, ∑ i : Fin a, x h i • ρ h (v i)
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  refine ⟨a,q,?_,?_,?_⟩
  · intro p
    refine ⟨fun h i => if h = 1 then (if i = v.symm p then 1 else 0) else 0,?_⟩
    simp [q,ite_smul]
  · intro g x
    simp only [q,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
    apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
    intro h
    simp [← mul_apply_eq_comp,← map_mul]
  · intro c h
    refine ⟨fun t => c t t,fun g t => ?_⟩
    have e := h g (g⁻¹*t) t
    rw [mul_inv_cancel_left] at e
    exact eq_sub_of_add_eq e.symm
