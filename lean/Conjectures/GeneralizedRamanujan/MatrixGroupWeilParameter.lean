import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.ConcreteWeilLift

theorem Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter :
  (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G : Subgroup (Module.End ℂ V)ˣ),
    letI : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
    let P := MvPolynomial (Module.End ℂ V →ₗ[ℂ] ℂ) ℂ
    let ev := fun (p : P) (x : Module.End ℂ V) => MvPolynomial.eval (fun l => l x) p
    let van := fun p : P => ∀ u ∈ G, ev p u.val = 0
    let T := fun X : Module.End ℂ V => ∀ p : P, van p → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0
    let D := Submodule.span ℂ {a | ∃ x y, T x ∧ T y ∧ a = x*y - y*x}
    (∀ u : (Module.End ℂ V)ˣ, (∀ p : P, van p → ev p u.val = 0) → u ∈ G) →
    ∀ (S : LieSubalgebra ℂ (Module.End ℂ V)) [LieAlgebra.IsKilling ℂ S], S.toSubmodule = D →
    ∀ (W : Type) [Group W] (d : W →* Multiplicative ℤ) (w : W), (d w).toAdd = 1 →
    ∀ (r : W →* G) [Finite (r.comp d.ker.subtype).range] (Q : ℝ), 1 < Q →
    let C := fun a : W => LinearMap.mulLeftRight ℂ ((r a).val.val, ((r a).val⁻¹).val)
    Module.End.IsSemisimple (r w).val.val →
    (∃ k : ℕ, k ≠ 0 ∧ ∀ x, T x → (C w ^ k) x - x ∈ D) →
    ∀ N : Module.End ℂ V, T N → C w N = (Q : ℂ)⁻¹ • N → (∀ u : d.ker, C u N = N) →
    ∃ (z : W →* ℂˣ) (n : ℕ) (ψ : W × Matrix.SpecialLinearGroup (Fin 2) ℂ →* G),
      (∀ a, (z a : ℂ) = ((Real.sqrt Q : ℂ)⁻¹) ^ (d a).toAdd) ∧
      2 ≤ n ∧ N ^ n = 0 ∧
      (∀ a, ψ (a,Matrix.SpecialLinearGroup.diag2 (z a) (Units.ne_zero _)) = r a) ∧
      (∀ u : d.ker, ψ (u.val,1) = r u) ∧
      (∀ t : ℂ, (ψ (1,Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t)).val.val =
        ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • N^k) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
        ∀ g, l ((ψ (1,g)).val.val v) = MvPolynomial.eval (fun i => g.val i.1 i.2) p) := by
  intro V _ _ _ G P ev van T D hc S _ hd W _ d w hw r fin Q hQ C hs hk N ht he hi
  let : Finite (ResearchSupport.Defs.Ramanujan.Integration.inertiaImage r d.ker) := fin
  obtain ⟨n,ψ,h⟩ := ResearchSupport.Defs.Ramanujan.Integration.concreteLift
    V G hc S hd W d w hw r Q hQ hs hk N ht he hi
  refine ⟨ResearchSupport.Defs.Ramanujan.Integration.halfNorm d Q hQ,n,ψ,?_,h⟩
  intro a
  simp [ResearchSupport.Defs.Ramanujan.Integration.halfNorm]
