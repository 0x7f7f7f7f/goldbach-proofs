import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.WeilDeligneLift

theorem Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift :
  (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G : Subgroup (Module.End ℂ V)ˣ),
    let P := MvPolynomial (Module.End ℂ V →ₗ[ℂ] ℂ) ℂ
    let ev := fun (p : P) (x : Module.End ℂ V) => MvPolynomial.eval (fun l => l x) p
    let van := fun p : P => ∀ u ∈ G, ev p u.val = 0
    (∀ u : (Module.End ℂ V)ˣ, (∀ p : P, van p → ev p u.val = 0) → u ∈ G) →
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (S : LieSubalgebra ℂ L) [LieAlgebra.IsKilling ℂ S]
    (π : L →ₗ[ℂ] Module.End ℂ V),
    (∀ a, ∀ p : P, van p → HasDerivAt (fun t : ℂ => ev p (1 + t • π a)) 0 0) →
    (∀ a b, π ⁅a,b⁆ = π a * π b - π b * π a) →
    ∀ (W : Type) [Group W] (U : Subgroup W) (w : W),
    Subgroup.closure (insert w (U : Set W)) = ⊤ →
    ∀ (r : W →* G) (z : W →* ℂˣ), (∀ u : U, z u = 1) →
    ∀ (I : Type) [Group I] [Fintype I] (q : U →* I)
    (ι : I → L ≃ₗ⁅ℂ⁆ L) (σ : L ≃ₗ⁅ℂ⁆ L) (τ : Equiv.Perm I),
    (∀ i j v, ι i (ι j v) = ι (i*j) v) →
    (∀ i v, σ (ι i v) = ι (τ i) (σ v)) →
    Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap →
    (∀ a, (r w).val.val * π a = π (σ a) * (r w).val.val) →
    (∀ (u : U) a, (r u).val.val * π a = π (ι (q u) a) * (r u).val.val) →
    ∀ e : L, σ e = (z w ^ 2 : ℂˣ).val • e → (∀ i, ι i e = e) →
    e ∈ S → IsNilpotent (LieAlgebra.ad ℂ L e) →
    ∃ (n : ℕ) (ψ : W × Matrix.SpecialLinearGroup (Fin 2) ℂ →* G),
      2 ≤ n ∧ (π e) ^ n = 0 ∧
      (∀ a, ψ (a,Matrix.SpecialLinearGroup.diag2 (z a) (Units.ne_zero _)) = r a) ∧
      (∀ u : U, ψ (u.val,1) = r u) ∧
      (∀ t : ℂ, (ψ (1,Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t)).val.val =
        ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • (π e)^k) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
        ∀ g, l ((ψ (1,g)).val.val v) = MvPolynomial.eval (fun i => g.val i.1 i.2) p) := by
  intro V _ _ _ G P ev van hc
  exact ResearchSupport.Defs.Ramanujan.Integration.weilDeligneLift V G hc
