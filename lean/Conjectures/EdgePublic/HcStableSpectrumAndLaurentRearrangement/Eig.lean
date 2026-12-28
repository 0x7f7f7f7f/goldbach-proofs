import Mathlib
noncomputable section
open scoped Classical
namespace Stable
theorem eig {V I : Type} [AddCommGroup V] [Module ℂ V]
    (S:Module.End ℂ V) (b:ℕ) (q:ℝ)
    (u:I → V) (j:I → ℕ) (σ:Equiv.Perm I)
    (hj:∀ i, j (σ i)=j i) (hb:σ^b=1)
    (h:∀ i, S (u i)=(↑(q^(j i)):ℂ) • u (σ i)) :
    ∀ i, (S^b) (u i)=(↑(q^(b*j i)):ℂ) • u i := by
  have aux (n : ℕ) (i : I) : (S^n) (u i)=(↑(q^(n*j i)):ℂ) • u ((σ^n) i) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, hj, pow_succ, Equiv.Perm.mul_apply,
        smul_smul, add_mul, one_mul, add_comm, pow_add, Complex.ofReal_mul]
  simpa [hb] using aux b
end Stable
