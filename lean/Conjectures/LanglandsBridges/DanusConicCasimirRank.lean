import Mathlib

theorem Conjectures.LanglandsBridges.DanusConicCasimirRank : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (S : Submodule k V) (c : Module.End k V)
      (C E P : Fin 3 → Module.End k V) (m n : ℕ),
      c = ∑ i, C i →
      (∀ i, Module.finrank k (LinearMap.range (P i)) ≤ 3*n) →
      (∀ i, Module.finrank k (LinearMap.range (E i)) ≤ n+m) →
      (∀ v ∈ S, (∑ i, P i v) = c (c v) + (4:k) • c v - ∑ i, C i (C i v)) →
      (∀ v ∈ S, (∑ i, C i (C i v)) = (6:k) • c v + (24:k) • v + ∑ i, E i v) →
      (∀ v, c v = (6:k) • v → v = 0) → (∀ v, c v = (-4:k) • v → v = 0) →
      Module.finrank k S ≤ 12*n + 3*m) := by
  classical
  intro k V _ _ _ _ _ S c C E P m n _ hp he h1 h2 h6 h4
  let f : Module.End k V := c - (6:k) • LinearMap.id
  let g : Module.End k V := c - (-4:k) • LinearMap.id
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    exact h6 v (sub_eq_zero.mp h)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    exact h4 v (sub_eq_zero.mp h)
  let L : S →ₗ[k] ((∀ i, LinearMap.range (P i)) × (∀ i, LinearMap.range (E i))) := {
    toFun := fun v => (fun i => (P i).rangeRestrict v.val, fun i => (E i).rangeRestrict v.val)
    map_add' := by intro a b; ext <;> simp
    map_smul' := by intro a b; ext <;> simp }
  have hl : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hz (i) : P i v.val = 0 := congrArg Subtype.val (congrFun (congrArg Prod.fst hv) i)
    have hw (i) : E i v.val = 0 := congrArg Subtype.val (congrFun (congrArg Prod.snd hv) i)
    have ht := h1 v.val v.property
    rw [h2 v.val v.property] at ht
    simp only [hz, hw, Finset.sum_const_zero, add_zero] at ht
    apply Subtype.ext
    apply hg
    apply hf
    change f (g v.val) = f (g 0)
    rw [map_zero, map_zero]
    change c (c v.val - (-4:k) • v.val) - (6:k) • (c v.val - (-4:k) • v.val) = 0
    rw [map_sub, map_smul]
    calc
      _ = c (c v.val) + (4:k) • c v.val - ((6:k) • c v.val + (24:k) • v.val) := by module
      _ = 0 := ht.symm
  have hd := LinearMap.finrank_le_finrank_of_injective hl
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype, Fin.sum_univ_three,
    Fin.sum_univ_three] at hd
  have := hp 0
  have := hp 1
  have := hp 2
  have := he 0
  have := he 1
  have := he 2
  omega
