import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusTraceConductorLattice : (by
  classical
  exact
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L]
      (A R : Subring K) (N : Subring L) (tr : L →ₗ[K] K) (c : K),
      (∀ r ∈ R, algebraMap K L r ∈ N) → c ≠ 0 →
      (∀ x : K, (∀ r ∈ R, r*x ∈ A) ↔ ∃ y ∈ R, x = c*y) →
      ∀ h : L,
        ((∀ n ∈ N, tr (h*n) ∈ A) ↔
          ∃ z : L, h = algebraMap K L c * z ∧ ∀ n ∈ N, tr (z*n) ∈ R)) := by
  classical
  intro K L _ _ _ A R N tr c hr hc hA h
  constructor
  · intro hh
    let z := c⁻¹ • h
    have he : h = algebraMap K L c * z := by
      rw [← Algebra.smul_def]
      exact (smul_inv_smul₀ hc h).symm
    refine ⟨z,he,?_⟩
    intro n hn
    have hm : ∀ r ∈ R, r * tr (h*n) ∈ A := by
      intro r hrr
      have eq : h * (algebraMap K L r * n) = r • (h*n) := by
        rw [Algebra.smul_def,mul_left_comm]
      simpa only [eq,map_smul,smul_eq_mul] using hh _ (N.mul_mem (hr r hrr) hn)
    obtain ⟨y,hy,ey⟩ := (hA _).mp hm
    rw [he, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul] at ey
    rwa [mul_left_cancel₀ hc ey]
  · rintro ⟨z,rfl,hz⟩ n hn
    rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
    simpa using (hA (c * tr (z*n))).mpr ⟨_,hz n hn,rfl⟩ 1 R.one_mem
