import Mathlib

theorem Conjectures.Liuxiv.QuasisplitPinConjugate : (∀ (Γ Δ E : Type) [Group Γ] [Finite Γ] [Fintype Δ] [DecidableEq Δ] [MulAction Γ Δ]
  [Field E] [MulSemiringAction Γ E]
  (x y : Δ → Eˣ),
  (∀ g : Γ, ∀ i, g • (x i : E) = (x (g • i) : E)) →
  (∀ g : Γ, ∀ i, g • (y i : E) = (y (g • i) : E)) →
  let L := Multiplicative (Δ → ℤ)
  let root := fun i : Δ => Multiplicative.ofAdd (fun j : Δ => if j = i then (1 : ℤ) else 0)
  let act := fun (g : Γ) (v : L) => Multiplicative.ofAdd (fun i => v.toAdd (g⁻¹ • i))
  ∃! t : L →* Eˣ, (∀ g : Γ, ∀ v, (t (act g v) : E) = g • (t v : E)) ∧
    (∀ i, t (root i) * x i = y i)) := by
  intro Γ Δ E _ _ _ _ _ _ _ x y hx hy L root act
  let r := fun i => y i / x i
  let T : L →* Eˣ :=
    { toFun := fun v => ∏ i, (r i) ^ (v.toAdd i)
      map_one' := by simp
      map_mul' := by
        intro a b
        change (∏ i, r i ^ (a.toAdd i + b.toAdd i)) = _
        simp only [zpow_add, Finset.prod_mul_distrib] }
  refine ⟨T, ⟨?_,?_⟩, ?_⟩
  · intro g v
    let e := MulSemiringAction.toRingEquiv Γ E g
    have h (i : Δ) : e (r i : E) = (r (g • i) : E) := by
      have h₁ : e (x i : E) = (x (g • i) : E) := hx g i
      have h₂ : e (y i : E) = (y (g • i) : E) := hy g i
      simp only [r, Units.val_div_eq_div_val, map_div₀, h₁, h₂]
    change (↑(∏ i, r i ^ v.toAdd (g⁻¹ • i)) : E) = e ↑(∏ i, r i ^ v.toAdd i)
    simp only [Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀, h]
    apply Finset.prod_equiv (MulAction.toPerm g⁻¹) (by simp)
    intro i _
    simp
  · intro i
    change (∏ j, r j ^ (if j=i then (1:ℤ) else 0)) * x i = y i
    simp [r]
  · rintro S ⟨_,hs⟩
    have hS (i : Δ) : S (root i) = r i := by
      dsimp only [r]
      rw [← hs i,mul_div_cancel_right]
    apply MonoidHom.ext
    intro v
    have hv : (∏ i, root i ^ v.toAdd i) = v := by
      apply Multiplicative.toAdd.injective
      funext j
      simp [toAdd_prod, Finset.sum_apply, root]
    calc
      S v = S (∏ i, root i ^ v.toAdd i) := congrArg S hv.symm
      _ = T v := by simp [map_prod, map_zpow, hS,T]
