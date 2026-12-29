import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylTrace

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ

/-- The torus average of the character times squared Weyl density.
The normalizing integral is kept on the left, so there is no need to compute the
order of the Weyl group. This is the multiplicity step in Theorem 37.4 (8) of
Jihao Liu, Global Langlands functoriality over function fields, liuxiv 2612.0205v1,
p. 2037, https://jihaoliu.org/abs/2612.0205v1/. The proof uses algebraic
differentiation and a quadratic Casimir computation over the original field. -/
theorem inv_formula {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] EIC.Space K}
    (hf : ACG.Model K f) {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {B : Module.Basis ι K (ell K n)} {μ : ι → EIC.L} (hw : Homogeneous hf B μ) :
    (Module.finrank K (inv K n) : ℝ) * W (fun _ => 1) = W (fun t => ∑ i, psi t (μ i)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := (Weyl.root_rep hw).constant_term
  rw [← Weyl.inv_finrank hw] at h
  have he := congrArg (Int.cast (R := ℝ)) h
  rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at he
  rw [Weyl.W_one, Weyl.W_sum, ← mul_assoc]
  exact congrArg (· * Weyl.coeffVol) he.symm

end AQ
