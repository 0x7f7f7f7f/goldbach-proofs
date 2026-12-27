import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.DerivedTangent
import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.WeilDegree
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem concreteLift
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (S : LieSubalgebra ℂ (Module.End ℂ V)) [LieAlgebra.IsKilling ℂ S]
    (hd : S.toSubmodule = derivedSpace G)
    (W : Type) [Group W] (d : W →* Multiplicative ℤ) (w : W) (hw : (d w).toAdd = 1)
    (r : W →* G) [Finite (inertiaImage r d.ker)] (Q : ℝ) (hQ : 1 < Q)
    (hs : Module.End.IsSemisimple (r w).val.val)
    (hk : ∃ k : ℕ, k ≠ 0 ∧ ∀ x, Tangent G x →
      (conjMap (r w).val ^ k) x - x ∈ derivedSpace G)
    (N : Module.End ℂ V) (ht : Tangent G N)
    (he : conjMap (r w).val N = (Q : ℂ)⁻¹ • N)
    (hi : ∀ u : d.ker, conjMap (r u).val N = N) :
    ∃ (n : ℕ) (ψ : W × SL →* G), 2 ≤ n ∧ N ^ n = 0 ∧
      (∀ a, ψ (a,diagonal (halfNorm d Q hQ a)) = r a) ∧ (∀ u : d.ker, ψ (u.val,1) = r u) ∧
      (∀ t, (ψ (1,upper t)).val.val = truncated n N t) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ g,
        l ((ψ (1,g)).val.val v) = MvPolynomial.eval (entries g) p := by
  let z := halfNorm d Q hQ
  have hz : (z w : ℂ)^2 = (Q : ℂ)⁻¹ := halfNorm_frobenius d Q hQ w hw
  have hlt : ‖(z w : ℂ)^2‖ < 1 := halfNorm_contracts d Q hQ w hw
  obtain ⟨k,hk,hpow⟩ := hk
  have hcN : conjMap (r w).val N = (z w : ℂ)^2 • N := by rw [he,hz]
  have hN : N ∈ S := by
    have hu := hpow N ht
    rw [← hd] at hu
    have hp (m : ℕ) : (conjMap (r w).val ^ m) N = ((z w : ℂ)^2)^m • N := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hcN,smul_smul,← pow_succ]
    have hne : ((z w : ℂ)^2)^k - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro eq
      have h := pow_lt_one₀ (norm_nonneg _) hlt hk
      rw [← norm_pow,eq,norm_one] at h
      exact (lt_irrefl _) h
    rw [hp,show ((z w : ℂ)^2)^k • N - N = (((z w : ℂ)^2)^k - 1) • N by rw [sub_smul,one_smul]] at hu
    have h := S.smul_mem ((((z w : ℂ)^2)^k - 1)⁻¹) hu
    rw [inv_smul_smul₀ hne] at h
    exact h
  have hsT (x : S) : Tangent G x.val := derivedTangent G x.val (hd ▸ x.property)
  have hcS : ∀ u ∈ G, ∀ x ∈ S, conjMap u x ∈ S := by
    intro u hu x hx
    change x ∈ S.toSubmodule at hx
    change _ ∈ S.toSubmodule
    rw [hd] at hx ⊢
    exact derivedStable G u hu x hx
  let : LieAlgebra.IsKilling ℂ (⊤ : LieSubalgebra ℂ S) :=
    LieAlgebra.isKilling_of_equiv (LieSubalgebra.topEquiv (R := ℂ) (L := S)).symm
  exact matrixLift V G hc S hsT hcS ⊤ W d.ker w (inertiaGenerates d w hw) r z
    (halfNorm_inertia d Q hQ) hlt (Conjectures.GeneralizedRamanujan.SemisimpleConjugation V _ hs)
    ⟨1,one_ne_zero,fun _ => LieSubalgebra.mem_top _⟩ ⟨N,hN⟩ hcN hi

end
end ResearchSupport.Defs.Ramanujan.Integration
