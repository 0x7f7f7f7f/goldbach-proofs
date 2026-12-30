import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusPencilDoubleEvaluation : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (s t : k), s ≠ t →
      ∃ e : (V × V) ≃ₗ[k] (V × V),
        (∀ p, e p = (p.1+s • p.2,p.1+t • p.2)) ∧
        (∀ p, (e.symm p).2 = (t-s)⁻¹ • (p.2-p.1)) ∧
        (∀ (D : Submodule k V),
          (Submodule.prod D D).map e.toLinearMap = Submodule.prod D D)) := by
  classical
  intro k V _ _ _ s t h
  have hts : t-s ≠ 0 := sub_ne_zero.mpr h.symm
  let f : V × V → V × V := fun p => (p.1+s•p.2,p.1+t•p.2)
  let g : V × V → V × V := fun p =>
    (p.1-s•((t-s)⁻¹•(p.2-p.1)),(t-s)⁻¹•(p.2-p.1))
  have hleft (p : V × V) : g (f p) = p := by
    have hb : (t-s)⁻¹ • ((p.1+t•p.2)-(p.1+s•p.2)) = p.2 := by
      rw [show (p.1+t•p.2)-(p.1+s•p.2) = (t-s)•p.2 by module,
        smul_smul, inv_mul_cancel₀ hts, one_smul]
    apply Prod.ext
    · change p.1+s•p.2-s•((t-s)⁻¹•((p.1+t•p.2)-(p.1+s•p.2))) = p.1
      rw [hb]
      abel
    · exact hb
  have hright (p : V × V) : f (g p) = p := by
    let b := (t-s)⁻¹•(p.2-p.1)
    have hb : (t-s)•b = p.2-p.1 := by
      dsimp [b]
      rw [smul_smul, mul_inv_cancel₀ hts, one_smul]
    apply Prod.ext
    · change p.1-s•b+s•b = p.1
      abel
    · change p.1-s•b+t•b = p.2
      calc
        p.1-s•b+t•b = p.1+(t-s)•b := by module
        _ = p.2 := by rw [hb]; abel
  let e : (V × V) ≃ₗ[k] (V × V) :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      map_add' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        apply Prod.ext
        · change (a+c)+s•(b+d) = (a+s•b)+(c+s•d)
          module
        · change (a+c)+t•(b+d) = (a+t•b)+(c+t•d)
          module
      map_smul' := by
        intro u
        rintro ⟨a,b⟩
        apply Prod.ext
        · change u•a+s•(u•b) = u•(a+s•b)
          module
        · change u•a+t•(u•b) = u•(a+t•b)
          module }
  refine ⟨e, fun _ => rfl, fun _ => rfl, ?_⟩
  intro D
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_map.mp hx with ⟨p,hp,rfl⟩
    change p.1 ∈ D ∧ p.2 ∈ D at hp
    change p.1+s•p.2 ∈ D ∧ p.1+t•p.2 ∈ D
    exact ⟨D.add_mem hp.1 (D.smul_mem s hp.2),
      D.add_mem hp.1 (D.smul_mem t hp.2)⟩
  · intro p hp
    change p.1 ∈ D ∧ p.2 ∈ D at hp
    have hb : (t-s)⁻¹•(p.2-p.1) ∈ D :=
      D.smul_mem _ (D.sub_mem hp.2 hp.1)
    apply Submodule.mem_map.mpr
    refine ⟨g p, ?_, hright p⟩
    exact ⟨D.sub_mem hp.1 (D.smul_mem s hb), hb⟩
