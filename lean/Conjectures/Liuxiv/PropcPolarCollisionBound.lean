import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.PropcPolarCollisionBound : (∀ (n r l : ℕ) (α : Fin r → Fin n → ℝ) (E : Set (Fin (l+1) × Fin (l+1))),
    let V := Submodule.span ℝ (Set.range α)
    let P := fun x y : V => ∑ a, (∑ i, α a i * x.val i) * (∑ i, α a i * y.val i)
    let d := l * Module.finrank ℝ V
    (∀ u : Fin (l+1) → ℝ, (∀ e ∈ E, u e.1 = u e.2) → ∀ i, u i = u 0) →
    (∀ x : V, x ≠ 0 → 0 < P x x) ∧
    ∀ W : Submodule ℝ (Fin (l+1) → V),
      (∀ f, f ∈ W ↔ ∀ e ∈ E, P (f e.1 - f e.2) (f e.1 - f e.2) = 0) →
      Module.finrank ℝ ((Fin (l+1) → V) ⧸ W) = d ∧
      (2 ≤ d → ∀ C : CochainComplex (ModuleCat.{0} ℝ) ℤ,
        (∀ i : ℤ, i < 0 → Function.Exact (C.d (i-1) i).hom (C.d i (i+1)).hom) →
        let q := 2 - 2 * (Module.finrank ℝ ((Fin (l+1) → V) ⧸ W) : ℤ)
        q < 0 ∧ Subsingleton (C.homology q))) := by
  intro n r l α E V P d hc
  have hpos (x : V) (hx : x ≠ 0) : 0 < P x x := by
    have he : ∃ a, α a ⬝ᵥ x.val ≠ 0 := by
      by_contra! hz
      have hh : ∀ y ∈ Submodule.span ℝ (Set.range α), y ⬝ᵥ x.val = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hm => obtain ⟨i,rfl⟩ := hm; exact hz i
        | zero => simp
        | add y z _ _ h1 h2 => rw [add_dotProduct,h1,h2,add_zero]
        | smul t y _ h1 => rw [smul_dotProduct,h1,smul_zero]
      exact hx (Subtype.ext (dotProduct_self_eq_zero.mp (hh x.val x.property)))
    obtain ⟨a,ha⟩ := he
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    exact ⟨a,Finset.mem_univ _,mul_self_pos.mpr ha⟩
  refine ⟨hpos,?_⟩
  intro W hw
  have he (f : W) (i : Fin (l+1)) : f.val i = f.val 0 := by
    apply Subtype.ext
    funext j
    apply hc (fun t => (f.val t).val j) _ i
    intro e he
    have h : f.val e.1 = f.val e.2 := by
      apply sub_eq_zero.mp
      by_contra hh
      exact (hpos _ hh).ne' ((hw _).mp f.property e he)
    exact congrArg (fun z : V => z.val j) h
  let e : W ≃ₗ[ℝ] V :=
    { toFun := fun f => f.val 0
      invFun := fun x => ⟨fun _ => x,(hw _).mpr (by intro i _; simp [P])⟩
      left_inv := fun f => Subtype.ext (funext (fun i => (he f i).symm))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdim : Module.finrank ℝ ((Fin (l+1) → V) ⧸ W) = d := by
    have hh := W.finrank_quotient_add_finrank
    rw [e.finrank_eq,Module.finrank_pi_fintype] at hh
    simp [add_mul] at hh
    unfold d
    omega
  refine ⟨hdim,?_⟩
  intro hd C hf q
  have hq : q < 0 := by unfold q; omega
  refine ⟨hq,ModuleCat.isZero_iff_subsingleton.mp ?_⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    C.exactAt_iff' (q-1) q (q+1) (by simp) (by simp),
    CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact hf q hq
