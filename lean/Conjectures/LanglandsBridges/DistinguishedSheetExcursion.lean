import Mathlib
namespace Sheets
open scoped Classical
variable {k G X V : Type} [Field k] [Group G] [MulAction G X] [AddCommGroup V] [Module k V]
theorem existsA (o : X) (r : X → G) (hr : ∀ x : X, r x • o = x)
    (ρ : MulAction.stabilizer G o →* Module.End k V) :
    ∃! A : G →* Module.End k (X → V),
      ∀ (g : G) (x : X) (h : MulAction.stabilizer G o), g * r x = r (g • x) * (h : G) →
        ∀ w : X → V, A g w (g • x) = ρ h (w x) := by
  let c : G → X → MulAction.stabilizer G o := fun g x =>
    ⟨(r (g • x))⁻¹ * (g * r x), by
      change ((r (g • x))⁻¹ * (g * r x)) • o = o
      rw [mul_smul, mul_smul, hr, inv_smul_eq_iff]
      simp [hr]⟩
  have cm (g u : G) (x : X) : c (g*u) x = c g (u • x) * c u x := by
    apply Subtype.ext
    change (r ((g*u) • x))⁻¹ * (g*u*r x) =
      ((r (g • u • x))⁻¹ * (g * r (u • x))) * ((r (u • x))⁻¹ * (u * r x))
    rw [mul_smul]
    group
  have co (x : X) : c 1 x = 1 := by
    apply Subtype.ext
    change (r ((1:G) • x))⁻¹ * (1*r x) = 1
    simp
  let B : G → Module.End k (X → V) := fun g =>
    { toFun := fun w y => ρ (c g (g⁻¹ • y)) (w (g⁻¹ • y))
      map_add' := by intro w v;funext y;exact map_add (ρ _) _ _
      map_smul' := by intro a w;funext y;exact map_smul (ρ _) _ _ }
  have be (g : G) (w : X → V) (x : X) : B g w (g • x) = ρ (c g x) (w x) := by
    change ρ (c g (g⁻¹ • g • x)) (w (g⁻¹ • g • x)) = _
    rw [inv_smul_smul]
  let A : G →* Module.End k (X → V) :=
    { toFun := B
      map_one' := by
        apply LinearMap.ext
        intro w
        funext x
        change B 1 w x = w x
        simpa [co] using be 1 w x
      map_mul' := by
        intro g u
        apply LinearMap.ext
        intro w
        funext y
        change B (g*u) w y = B g (B u w) y
        obtain ⟨x,rfl⟩ : ∃ x : X, (g*u) • x = y := ⟨_,smul_inv_smul _ _⟩
        rw [be, mul_smul, be, be, cm, map_mul]
        rfl }
  refine ⟨A, ?_, ?_⟩
  · intro g x h hh w
    have eh : c g x = h := by
      apply Subtype.ext
      change (r (g • x))⁻¹ * (g * r x) = (h : G)
      rw [hh,inv_mul_cancel_left]
    exact (be g w x).trans (by rw [eh])
  · intro D hD
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro w
    funext y
    obtain ⟨x,rfl⟩ : ∃ x : X, g • x = y := ⟨_,smul_inv_smul _ _⟩
    have hc : g * r x = r (g • x) * (c g x : G) := by
      change g * r x = r (g • x) * ((r (g • x))⁻¹ * (g * r x))
      rw [mul_inv_cancel_left]
    exact (hD g x _ hc w).trans (be g w x).symm
end Sheets
namespace Sheets
open scoped Classical
variable {k G X V : Type} [Field k] [Group G] [MulAction G X] [AddCommGroup V] [Module k V]
theorem spans (o : X) (ρ : MulAction.stabilizer G o →* Module.End k V)
    (A : G →* Module.End k (X → V)) (put : V →ₗ[k] (X → V))
    (hp : ∀ v, put v o = v)
    (he : ∀ (h : MulAction.stabilizer G o) (w : X → V), A (h : G) w o = ρ h (w o))
    (ha : ∀ (h : MulAction.stabilizer G o) (v : V), A (h : G) (put v) = put (ρ h v))
    (D : Subgroup (MulAction.stabilizer G o)) (v : V) :
    put v ∈ Submodule.span k {w : X → V | ∃ h ∈ D, ∃ f : X → V, w = A (h : G) f - f} ↔
    v ∈ Submodule.span k {u : V | ∃ h ∈ D, ∃ z : V, u = ρ h z - z} := by
  let P := Submodule.span k {w : X → V | ∃ h ∈ D, ∃ f : X → V, w = A (h : G) f - f}
  let Q := Submodule.span k {u : V | ∃ h ∈ D, ∃ z : V, u = ρ h z - z}
  constructor
  · intro hv
    have inc : P ≤ Q.comap (LinearMap.proj o) := by
      apply Submodule.span_le.mpr
      rintro w ⟨h,hd,f,rfl⟩
      change (A (h : G) f - f) o ∈ Q
      exact Submodule.subset_span ⟨h,hd,f o,by rw [Pi.sub_apply,he]⟩
    have hc : put v o ∈ Q := inc hv
    rwa [hp] at hc
  · intro hv
    have inc : Q ≤ P.comap put := by
      apply Submodule.span_le.mpr
      rintro u ⟨h,hd,z,rfl⟩
      change put (ρ h z - z) ∈ P
      exact Submodule.subset_span ⟨h,hd,put z,by rw [map_sub,ha]⟩
    exact inc hv
end Sheets
namespace Sheets
open scoped Classical
variable {k G X V : Type} [Field k] [Group G] [MulAction G X] [AddCommGroup V] [Module k V]
theorem action (o : X) (r : X → G) (ho : r o = 1) (hr : ∀ x : X, r x • o = x)
    (ρ : MulAction.stabilizer G o →* Module.End k V)
    (A : G →* Module.End k (X → V))
    (he : ∀ (g : G) (x : X) (h : MulAction.stabilizer G o), g * r x = r (g • x) * (h : G) →
        ∀ w : X → V, A g w (g • x) = ρ h (w x)) :
    let put := fun (v : V) (x : X) => if x = o then v else 0
    (∀ (h : MulAction.stabilizer G o) (w : X → V), A (h : G) w o = ρ h (w o)) ∧
    (∀ (h : MulAction.stabilizer G o) (v : V), A (h : G) (put v) = put (ρ h v)) ∧
    (∀ g : G, g • o ≠ o → ∀ v : V, A g (put v) o = 0) := by
  intro put
  have fix (h : MulAction.stabilizer G o) : (h : G) • o = o := h.property
  have atO (h : MulAction.stabilizer G o) (w : X → V) :
      A (h : G) w o = ρ h (w o) := by
    have e := he (h : G) o h (by rw [fix, ho, mul_one, one_mul]) w
    rwa [fix] at e
  have away (g : G) (y : X) (hgo : g • o ≠ y) (v : V) : A g (put v) y = 0 := by
    let x := g⁻¹ • y
    have hx : g • x = y := smul_inv_smul g y
    have hxo : x ≠ o := fun e => hgo (e ▸ hx)
    let t : MulAction.stabilizer G o :=
      ⟨(r y)⁻¹ * (g * r x), by
        change ((r y)⁻¹ * (g * r x)) • o = o
        rw [mul_smul, mul_smul, hr, hx, inv_smul_eq_iff]
        exact (hr y).symm
        ⟩
    have e := he g x t (by rw [hx]; exact (mul_inv_cancel_left (r y) _).symm) (put v)
    rw [hx] at e
    exact e.trans (by simp [put, hxo])
  refine ⟨atO, ?_, fun g hg => away g o hg⟩
  intro h v
  funext y
  by_cases hy : y = o
  · subst y
    rw [atO]
    simp [put]
  · rw [away _ _ (by rw [fix];exact Ne.symm hy)]
    simp [put, hy]
end Sheets

theorem Conjectures.LanglandsBridges.DistinguishedSheetExcursion : (by
  classical
  exact
    ∀ (k G X V : Type) [Field k] [Group G] [Fintype X] [MulAction G X]
      [AddCommGroup V] [Module k V] (o : X) (r : X → G),
      r o = 1 → (∀ x : X, r x • o = x) →
      let H := MulAction.stabilizer G o
      ∀ ρ : H →* Module.End k V,
        let put := fun (v : V) (x : X) => if x = o then v else 0
        ∃! A : G →* Module.End k (X → V),
          (∀ (g : G) (x : X) (h : H), g * r x = r (g • x) * (h : G) →
            ∀ w : X → V, A g w (g • x) = ρ h (w x)) ∧
          (∀ (h : H) (v : V), A (h : G) (put v) o = ρ h v) ∧
          (∀ g : G, g • o ≠ o → ∀ v : V, A g (put v) o = 0) ∧
          ∀ D : Subgroup H,
            (∀ v : V, (∀ h ∈ D, A (h : G) (put v) = put v) ↔ (∀ h ∈ D, ρ h v = v)) ∧
            (∀ ξ : (V →ₗ[k] k),
              (∀ h ∈ D, ∀ w : X → V, ξ (A (h : G) w o) = ξ (w o)) ↔
              (∀ h ∈ D, ∀ v : V, ξ (ρ h v) = ξ v)) ∧
            (∀ v : V,
              put v ∈ Submodule.span k {w : X → V | ∃ h ∈ D, ∃ f : X → V, w = A (h : G) f - f} ↔
              v ∈ Submodule.span k {u : V | ∃ h ∈ D, ∃ z : V, u = ρ h z - z})) := by
  classical
  intro k G X V _ _ _ _ _ _ o r ho hr H ρ put
  obtain ⟨A,hA,huniq⟩ := Sheets.existsA o r hr ρ
  obtain ⟨he,ha,h0⟩ := Sheets.action o r ho hr ρ A hA
  have hp (v : V) : put v o = v := by simp [put]
  refine ⟨A, ⟨hA, ?_, h0, ?_⟩, fun B hB => huniq B hB.1⟩
  · intro h v
    rw [he, hp]
  · intro D
    refine ⟨?_, ?_, ?_⟩
    · intro v
      constructor
      · intro h h' hm
        have e := congrFun (h h' hm) o
        rwa [he,hp] at e
      · intro h h' hm
        rw [ha, h h' hm]
    · intro ξ
      constructor
      · intro h g hg v
        have e := h g hg (put v)
        rwa [he,hp] at e
      · intro h g hg w
        rw [he, h g hg]
    · let P : V →ₗ[k] (X → V) :=
        { toFun := put
          map_add' := by
            intro x y
            funext i
            by_cases h : i = o <;> simp [put,h]
          map_smul' := by
            intro x y
            funext i
            by_cases h : i = o <;> simp [put,h] }
      exact Sheets.spans o ρ A P hp he ha D
