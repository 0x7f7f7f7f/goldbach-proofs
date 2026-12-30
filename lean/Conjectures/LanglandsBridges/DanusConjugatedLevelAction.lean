import Mathlib

theorem Conjectures.LanglandsBridges.DanusConjugatedLevelAction : (by
  classical
  exact
    ∀ (E M D : Type) [Group E] [Group M] [Group D]
      (π : E →* M) (j : D →* E),
      Function.Surjective π → Function.Injective j → j.range.Normal →
      π.ker ≤ Subgroup.center E →
      ∃! a : M →* MulAut D,
        (∀ e x, j (a (π e) x) = e * j x * e⁻¹) ∧
        ∀ (m : M) (K : Subgroup D),
          (K.map (π.comp j)).map (MulAut.conj m).toMonoidHom =
            (K.map (a m).toMonoidHom).map (π.comp j)) := by
  intro E M D _ _ _ π j hπ hj hN hker
  have hconj : ∀ (e : E) (x : D), ∃ y, j y = e * j x * e⁻¹ := fun e x =>
    hN.conj_mem _ ⟨x, rfl⟩ e
  choose f hf using hconj
  let g : E → MulAut D := fun e =>
    { toFun := f e
      invFun := f e⁻¹
      left_inv := fun x => hj (by simp only [hf]; group)
      right_inv := fun x => hj (by simp only [hf]; group)
      map_mul' := fun x y => hj (by simp only [hf, map_mul]; group) }
  let G : E →* MulAut D :=
    { toFun := g
      map_one' := MulEquiv.ext fun x => hj (by change j (f 1 x) = j x; simp [hf])
      map_mul' := fun e e' => MulEquiv.ext fun x => hj (by
        change j (f (e * e') x) = j (f e (f e' x)); simp only [hf]; group) }
  have hG : ∀ e x, j (G e x) = e * j x * e⁻¹ := hf
  have hwd : ∀ e e', π e = π e' → G e = G e' := by
    intro e e' h
    have hk : e'⁻¹ * e ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have h1 : G (e'⁻¹ * e) = 1 := MulEquiv.ext fun x => hj (by
      change j (G _ x) = j x
      rw [hG, ← Subgroup.mem_center_iff.1 (hker hk) (j x), mul_inv_cancel_right])
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  let s := Function.surjInv hπ
  have hs : ∀ m, π (s m) = m := Function.surjInv_eq hπ
  let a : M →* MulAut D :=
    { toFun := fun m => G (s m)
      map_one' := by rw [hwd (s 1) 1 (by rw [hs, map_one]), map_one]
      map_mul' := fun m m' => by rw [hwd (s (m * m')) (s m * s m') (by rw [hs, map_mul, hs, hs]), map_mul] }
  have ha : ∀ e x, j (a (π e) x) = e * j x * e⁻¹ := fun e x => by
    change j (G (s (π e)) x) = _
    rw [hwd _ _ (hs _), hG]
  refine ⟨a, ⟨ha, fun m K => ?_⟩, fun a' ha' => MonoidHom.ext fun m => MulEquiv.ext fun x => hj ?_⟩
  · obtain ⟨e, rfl⟩ := hπ m
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    change π e * π (j x) * (π e)⁻¹ = π (j (a (π e) x))
    rw [ha, map_mul, map_mul, map_inv]
  · obtain ⟨e, rfl⟩ := hπ m
    rw [ha'.1, ha]
