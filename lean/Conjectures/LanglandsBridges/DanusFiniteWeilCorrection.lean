import Mathlib

theorem Conjectures.LanglandsBridges.DanusFiniteWeilCorrection : (by
  classical
  exact
    ∀ (W H G D : Type) [Group W] [Group H] [Group G] [Group D]
      [TopologicalSpace W] [TopologicalSpace H] [IsTopologicalGroup H]
      (d : W →* Multiplicative ℤ) (φ : W) (B : W →* H)
      (f : G →* H) (p : H →* D) (z : H) (m : ℕ),
      Continuous B → IsLocallyConstant (fun w => (d w).toAdd) →
      d φ = Multiplicative.ofAdd 1 → Set.Finite (B '' (d.ker : Set W)) →
      z ∈ Subgroup.centralizer (Set.range B ∪ Set.range f) →
      p z = 1 → 0 < m → z ^ m = B φ ^ m →
      ∃ B₀ : W →* H, Continuous B₀ ∧ (Set.range B₀).Finite ∧
        B₀ φ ^ m = 1 ∧ (∀ w, B w = z ^ (d w).toAdd * B₀ w) ∧
        (∀ w ∈ d.ker, B₀ w = B w) ∧ (∀ w, p (B₀ w) = p (B w)) ∧
        ∀ w g, B₀ w * f g * (B₀ w)⁻¹ = B w * f g * (B w)⁻¹) := by
  classical
  intro W H G D _ _ _ _ _ _ _ d φ B f p z m hB hd hφ hfin hz hp hm hpow
  have hBZ (w : W) : Commute (B w) z :=
    Subgroup.mem_centralizer_iff.mp hz _ (Or.inl ⟨w, rfl⟩)
  have hfZ (g : G) : Commute (f g) z :=
    Subgroup.mem_centralizer_iff.mp hz _ (Or.inr ⟨g, rfl⟩)
  let B₀ : W →* H :=
    { toFun := fun w => B w * z ^ (-(d w).toAdd)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [map_mul, map_mul, toAdd_mul, neg_add, zpow_add]
        exact (hBZ b).zpow_right _ |>.mul_mul_mul_comm _ _ }
  have hdef (w : W) : B₀ w = B w * z ^ (-(d w).toAdd) := rfl
  have hker (w : W) (hw : w ∈ d.ker) : B₀ w = B w := by
    simp [hdef, MonoidHom.mem_ker.mp hw]
  have horder : B₀ φ ^ m = 1 := by
    rw [hdef, hφ, toAdd_ofAdd, zpow_neg, zpow_one,
      (hBZ φ).inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel]
  refine ⟨B₀, hB.mul (hd.comp (fun n : ℤ => z ^ (-n))).continuous, ?_, horder,
    ?_, hker, ?_, ?_⟩
  · have hcyc : (Subgroup.zpowers (B₀ φ) : Set H).Finite :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, horder⟩).finite_zpowers
    apply (Set.Finite.image2 (· * ·) hfin hcyc).subset
    rintro _ ⟨w, rfl⟩
    let n := (d w).toAdd
    have hdeg : d (φ ^ n) = d w := by
      apply Multiplicative.toAdd.injective
      simp [hφ, n]
    have hk : w * (φ ^ n)⁻¹ ∈ d.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hdeg, mul_inv_cancel]
    refine ⟨_, ⟨_, hk, rfl⟩, _, Subgroup.zpow_mem_zpowers (B₀ φ) n, ?_⟩
    change B (w * (φ ^ n)⁻¹) * B₀ φ ^ n = B₀ w
    rw [← hker _ hk, ← map_zpow, ← map_mul, inv_mul_cancel_right]
  · intro w
    rw [hdef, ← mul_assoc, ((hBZ w).zpow_right _).symm.eq, mul_assoc,
      zpow_neg, mul_inv_cancel, mul_one]
  · intro w
    simp [hdef, hp]
  · intro w g
    rw [hdef, mul_inv_rev, mul_assoc (B w) _ (f g),
      ((hfZ g).zpow_right _).symm.eq, ← mul_assoc (B w) (f g),
      mul_assoc, ← mul_assoc (z ^ (-(d w).toAdd)), mul_inv_cancel, one_mul]
