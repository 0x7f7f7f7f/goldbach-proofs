import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod

theorem Conjectures.LanglandsBridges.DanusTraceDirectionDichotomy : (by
  classical
  exact
    ∀ (k U V : Type) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] (D : U →ₗ[k] V) (h : Module.Dual k U),
      Function.Surjective D →
      (Function.Surjective (D.prod h) ↔ ∃ x ∈ LinearMap.ker D, h x ≠ 0) ∧
      ((¬ Function.Surjective (D.prod h)) ↔ ∃! l : Module.Dual k V, l.comp D = h)) := by
  classical
  intro k U V _ _ _ _ _ D h hD
  have hpart1 : Function.Surjective (D.prod h) ↔ ∃ x ∈ LinearMap.ker D, h x ≠ 0 := by
    constructor
    · intro hsurj
      obtain ⟨x, hx⟩ := hsurj (0, 1)
      have hDx : D x = 0 := congr_arg Prod.fst hx
      have hhx : h x = 1 := congr_arg Prod.snd hx
      exact ⟨x, hDx, by rw [hhx]; exact one_ne_zero⟩
    · rintro ⟨x0, hx0, hhx0⟩ ⟨v, c⟩
      rw [LinearMap.mem_ker] at hx0
      obtain ⟨u, hu⟩ := hD v
      let t : k := (c - h u) * (h x0)⁻¹
      refine ⟨u + t • x0, ?_⟩
      apply Prod.ext
      · change D (u + t • x0) = v
        rw [map_add, map_smul, hu, hx0, smul_zero, add_zero]
      · change h (u + t • x0) = c
        rw [map_add, map_smul, smul_eq_mul]
        dsimp only [t]
        rw [mul_assoc, inv_mul_cancel₀ hhx0, mul_one, add_sub_cancel]
  refine ⟨hpart1, ?_⟩
  constructor
  · intro hnot
    have hker : ∀ x ∈ LinearMap.ker D, h x = 0 := by
      intro x hx
      by_contra hne
      exact hnot (hpart1.mpr ⟨x, hx, hne⟩)
    let b := Module.Basis.ofVectorSpace k V
    let g : V →ₗ[k] U := b.constr k (fun i => Classical.choose (hD (b i)))
    have hDg : ∀ v : V, D (g v) = v := by
      have hcomp : D.comp g = LinearMap.id := by
        apply b.ext
        intro i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, g, Module.Basis.constr_basis]
        exact Classical.choose_spec (hD (b i))
      intro v
      exact LinearMap.congr_fun hcomp v
    let l : Module.Dual k V := h.comp g
    have hl : l.comp D = h := by
      ext u
      simp only [LinearMap.comp_apply, l]
      have hmem : u - g (D u) ∈ LinearMap.ker D := by
        rw [LinearMap.mem_ker, map_sub, hDg (D u), sub_self]
      have h0 := hker (u - g (D u)) hmem
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨l, hl, ?_⟩
    intro l' hl'
    ext v
    obtain ⟨u, rfl⟩ := hD v
    have h1 := LinearMap.congr_fun hl' u
    have h2 := LinearMap.congr_fun hl u
    exact h1.trans h2.symm
  · rintro ⟨l, hl, _⟩ hsurj
    obtain ⟨x, hx, hhx⟩ := hpart1.mp hsurj
    rw [LinearMap.mem_ker] at hx
    have h0 : h x = 0 := by
      rw [← hl, LinearMap.comp_apply, hx, map_zero]
    exact hhx h0
