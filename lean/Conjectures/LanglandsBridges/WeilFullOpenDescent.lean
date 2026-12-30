import Mathlib

theorem Conjectures.LanglandsBridges.WeilFullOpenDescent : (by
  classical
  exact
    ∀ (Γ D P : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
      [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
      (p : Γ →* D) (q : Γ →* P) (u : P →* D) (φ : Multiplicative ℤ →* D),
      let W := (p.comp (MonoidHom.fst Γ (Multiplicative ℤ))).eqLocus
        (φ.comp (MonoidHom.snd Γ (Multiplicative ℤ)))
      let V := (u.comp (MonoidHom.fst P (Multiplicative ℤ))).eqLocus
        (φ.comp (MonoidHom.snd P (Multiplicative ℤ)))
      Continuous q → IsOpenMap q → Function.Surjective q → u.comp q = p →
      ∃ b : W →* V, Continuous b ∧ IsOpenMap b ∧ Function.Surjective b ∧
        (∀ w, (b w).val = (q w.val.1, w.val.2)) ∧
        ∀ (H : Type) [Group H] [TopologicalSpace H] (a : W →* H),
          Continuous a → (∀ w : W, w.val.1 ∈ q.ker → a w = 1) →
          ∃! c : V →* H, Continuous c ∧ c.comp b = a) := by
  intro Γ D P _ _ _ _ _ _ _ _ _ _ _ p q u φ W V hqcont hqopen hqsurj huq
  have hu_apply : ∀ γ : Γ, u (q γ) = p γ := fun γ => by
    simpa [MonoidHom.comp_apply] using congrFun (congrArg DFunLike.coe huq) γ
  let b : W →* V :=
    { toFun := fun w =>
        ⟨(q w.val.1, w.val.2), by
          change u (q w.val.1) = φ w.val.2
          exact (hu_apply w.val.1).trans w.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  have hbcont : Continuous b :=
    Continuous.subtype_mk
      ((hqcont.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _
  have hbsurj : Function.Surjective b := by
    intro v
    rcases hqsurj v.val.1 with ⟨γ, hγ⟩
    have hw : (γ, v.val.2) ∈ W := by
      change p γ = φ v.val.2
      rw [← hu_apply γ, hγ]
      exact v.property
    refine ⟨⟨(γ, v.val.2), hw⟩, Subtype.ext ?_⟩
    simp [b, hγ]
  have hbopen : IsOpenMap b := by
    intro U hU
    rcases isOpen_induced_iff.mp hU with ⟨O, hO, rfl⟩
    have hqprod_open : IsOpenMap (Prod.map q (id : Multiplicative ℤ → Multiplicative ℤ)) :=
      hqopen.prodMap IsOpenMap.id
    have hEq : b '' (Subtype.val ⁻¹' O) =
        Subtype.val ⁻¹' (Prod.map q (id : Multiplicative ℤ → Multiplicative ℤ) '' O) := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.val, hw, rfl⟩
      · rintro ⟨⟨γ, m⟩, hγm, hv⟩
        have hqγ : q γ = v.val.1 := congrArg Prod.fst hv
        have hm : m = v.val.2 := congrArg Prod.snd hv
        have hw : (γ, m) ∈ W := by
          change p γ = φ m
          rw [← hu_apply γ, hqγ, hm]
          exact v.property
        exact ⟨⟨(γ, m), hw⟩, hγm, Subtype.ext hv⟩
    rw [hEq]
    exact (hqprod_open O hO).preimage continuous_subtype_val
  have hbquot : Topology.IsQuotientMap b := hbopen.isQuotientMap hbcont hbsurj
  refine ⟨b, hbcont, hbopen, hbsurj, fun _ => rfl, ?_⟩
  intro H _ _ a hacont haker
  let cFun : V → H := fun v => a (Function.surjInv hbsurj v)
  have hcomp : ∀ w : W, cFun (b w) = a w := by
    intro w
    set w' : W := Function.surjInv hbsurj (b w)
    have hbw : b w' = b w := Function.surjInv_eq hbsurj (b w)
    have hker : (w' * w⁻¹).val.1 ∈ q.ker := by
      change q (w'.val.1 * w.val.1⁻¹) = 1
      have hqeq : q w'.val.1 = q w.val.1 := congrArg (fun v : V => v.val.1) hbw
      simp [map_mul, map_inv, hqeq]
    have haeq : a (w' * w⁻¹) = 1 := haker (w' * w⁻¹) hker
    simp only [map_mul, map_inv] at haeq
    exact mul_inv_eq_one.mp haeq
  let c : V →* H :=
    { toFun := cFun
      map_one' := by
        calc cFun 1 = cFun (b 1) := by rw [map_one]
          _ = a 1 := hcomp 1
          _ = 1 := map_one a
      map_mul' := fun v₁ v₂ => by
        rcases hbsurj v₁ with ⟨w₁, rfl⟩
        rcases hbsurj v₂ with ⟨w₂, rfl⟩
        calc cFun (b w₁ * b w₂) = cFun (b (w₁ * w₂)) := by rw [map_mul]
          _ = a (w₁ * w₂) := hcomp (w₁ * w₂)
          _ = a w₁ * a w₂ := map_mul a w₁ w₂
          _ = cFun (b w₁) * cFun (b w₂) := by rw [hcomp w₁, hcomp w₂] }
  have hccont : Continuous c := by
    rw [hbquot.continuous_iff]
    have heq : (c ∘ b : W → H) = a := funext hcomp
    rwa [heq]
  have hccomp : c.comp b = a := MonoidHom.ext hcomp
  refine ⟨c, ⟨hccont, hccomp⟩, ?_⟩
  intro c' ⟨_, hc'⟩
  apply MonoidHom.ext
  intro v
  rcases hbsurj v with ⟨w, rfl⟩
  calc c' (b w) = (c'.comp b) w := rfl
    _ = a w := congrFun (congrArg DFunLike.coe hc') w
    _ = (c.comp b) w := (congrFun (congrArg DFunLike.coe hccomp) w).symm
    _ = c (b w) := rfl
