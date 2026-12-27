import Mathlib

theorem Conjectures.Goldbach.SplitCartanFixLinesIndexLeTwo : (by
  classical
  exact
    ∀ p : ℕ, p.Prime →
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p : ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p : ℤ) • h P.val = 0
        rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩
    ∀ (E : WeierstrassCurve ℚ) (e : T E ≃+ (Fin 2 → ZMod p))
      (U V : Submodule (ZMod p) (Fin 2 → ZMod p)),
      U ≠ ⊥ → V ≠ ⊥ → IsCompl U V →
      (∀ g : K ≃ₐ[ℚ] K,
        let sends (D R : Submodule (ZMod p) (Fin 2 → ZMod p)) :=
          ∀ v ∈ D, e (act E g (e.symm v)) ∈ R
        (sends U U ∧ sends V V) ∨ (sends U V ∧ sends V U)) →
      ∃ H : Subgroup (K ≃ₐ[ℚ] K),
        (∀ g : K ≃ₐ[ℚ] K, g ∈ H ↔
          (∀ v ∈ U, e (act E g (e.symm v)) ∈ U) ∧
          (∀ v ∈ V, e (act E g (e.symm v)) ∈ V)) ∧
        (∀ g : K ≃ₐ[ℚ] K, g ∉ H →
          (∀ v ∈ U, e (act E g (e.symm v)) ∈ V) ∧
          (∀ v ∈ V, e (act E g (e.symm v)) ∈ U)) ∧
        H.Normal ∧ H.index ≤ 2 ∧ ∀ g : K ≃ₐ[ℚ] K, g ^ 2 ∈ H) := by
  classical
  intro p hp K T act E e U V hU _ hUV h
  let G := K ≃ₐ[ℚ] K
  let f := fun (g : G) (v : Fin 2 → ZMod p) => e (act E g (e.symm v))
  have one (v) : f 1 v = v := by
    have hi (P : T E) : act E 1 P = P := by
      apply Subtype.ext
      rcases P with ⟨P,hP⟩
      cases P <;> rfl
    exact (congrArg e (hi (e.symm v))).trans (e.apply_symm_apply v)
  have mul (g h : G) (v) : f (g*h) v = f g (f h v) := by
    dsimp only [f]
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    generalize e.symm v = P
    rcases P with ⟨P,hP⟩
    cases P <;> rfl
  let F := fun g : G => (∀ v ∈ U, f g v ∈ U) ∧ (∀ v ∈ V, f g v ∈ V)
  let S := fun g : G => (∀ v ∈ U, f g v ∈ V) ∧ (∀ v ∈ V, f g v ∈ U)
  have both (g : G) : F g ∨ S g := h g
  have exc (g : G) (hs : S g) : ¬ F g := by
    intro hf
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have he := Submodule.disjoint_def.mp hUV.disjoint _ (hf.1 v hv) (hs.1 v hv)
    have hz : f g⁻¹ 0 = 0 := by
      dsimp only [f]
      rw [map_zero, show act E g⁻¹ 0 = 0 by rfl, map_zero]
    apply hv0
    rw [← one v, ← inv_mul_cancel g, mul, he, hz]
  have h1 : F 1 := ⟨fun v hv => (one v).symm ▸ hv, fun v hv => (one v).symm ▸ hv⟩
  let d := fun g : G => if F g then (0 : ZMod 2) else 1
  have dm (g h : G) : d (g*h) = d g + d h := by
    rcases both g with a|a <;> rcases both h with b|b
    · have z : F (g*h) := ⟨fun v hv => by rw [mul]; exact a.1 _ (b.1 _ hv),
        fun v hv => by rw [mul]; exact a.2 _ (b.2 _ hv)⟩
      simp [d, a, b, z]
    · have z : S (g*h) := ⟨fun v hv => by rw [mul]; exact a.2 _ (b.1 _ hv),
        fun v hv => by rw [mul]; exact a.1 _ (b.2 _ hv)⟩
      simp [d, a, exc _ b, exc _ z]
    · have z : S (g*h) := ⟨fun v hv => by rw [mul]; exact a.1 _ (b.1 _ hv),
        fun v hv => by rw [mul]; exact a.2 _ (b.2 _ hv)⟩
      simp [d, exc _ a, b, exc _ z]
    · have z : F (g*h) := ⟨fun v hv => by rw [mul]; exact a.2 _ (b.1 _ hv),
        fun v hv => by rw [mul]; exact a.1 _ (b.2 _ hv)⟩
      simp only [d, if_pos z, if_neg (exc _ a), if_neg (exc _ b)]
      decide
  let χ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd (d g)
      map_one' := congrArg Multiplicative.ofAdd (show d 1 = 0 by simp [d,h1])
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (dm g h) }
  have mem (g : G) : g ∈ χ.ker ↔ F g := by
    change d g = 0 ↔ F g
    by_cases a : F g <;> simp [d,a]
  refine ⟨χ.ker, mem, fun g hg => (both g).resolve_left (mt (mem g).mpr hg), inferInstance, ?_, ?_⟩
  · rw [Subgroup.index_ker]
    have hi := Nat.card_le_card_of_injective (fun a : χ.range => a.val) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using hi
  · intro g
    change d (g^2) = 0
    rw [sq, dm]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _

