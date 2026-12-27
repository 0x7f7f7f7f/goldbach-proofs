import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.IntegrateTriple
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem rootNilpotent (E H : Module.End ℂ V)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v) :
    IsNilpotent E := by
  let T : Module.End ℂ (Module.End ℂ V) :=
    { toFun := fun X => H * X - X * H
      map_add' := by intros; simp only [mul_add,add_mul]; abel
      map_smul' := by intros; simp [smul_sub] }
  have wt (k : ℕ) : T (E ^ k) = ((2 : ℂ) * k) • (E ^ k) := by
    change H * E ^ k - E ^ k * H = _
    have h : E * H = H * E - (2 : ℂ) • E := LinearMap.ext eh
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc (E ^ k) E H, h, mul_sub, mul_smul_comm,
        ← mul_assoc, ← mul_assoc, sub_sub_eq_add_sub, add_sub_right_comm,
        ← sub_mul, ih, smul_mul_assoc]
      module
  by_contra hn
  have hi : Function.Injective (fun i : ℕ => (2 : ℂ) * i) := by
    intro i j h
    simpa using h
  let : Finite ℕ := (T.eigenvectors_linearIndependent' _ hi (fun i => E ^ i)
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (wt i),fun h => hn ⟨i,h⟩⟩)).finite
  exact not_finite ℕ

theorem algebraicIntegration (E H F : Module.End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v) :
    ∃ (n : ℕ) (ρ : SL →* Module.End ℂ V), 2 ≤ n ∧ E ^ n = 0 ∧ F ^ n = 0 ∧
      (∀ t, ρ (upper t) = truncated n E t) ∧ (∀ t, ρ (lower t) = truncated n F t) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ g, l (ρ g v) = MvPolynomial.eval (entries g) p := by
  obtain ⟨a,ha⟩ := rootNilpotent E H eh
  obtain ⟨b,hb⟩ := rootNilpotent F (-H) (by
    intro v
    simp only [LinearMap.neg_apply, map_neg, hf]
    abel)
  let n := a+b+2
  have he : E ^ n = 0 := pow_eq_zero_of_le (by unfold n;omega : a ≤ n) ha
  obtain ⟨ρ,hr⟩ := integrate E H F ef eh hf n he
  exact ⟨n,ρ,by unfold n;omega,he,pow_eq_zero_of_le (by unfold n;omega : b ≤ n) hb,hr⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
