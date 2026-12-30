import Mathlib
open Polynomial

theorem Conjectures.LanglandsBridges.DanusProjectedCubeIncidenceFibres : (by
  classical
  exact
    ∀ (k R U : Type) [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
      [Algebra k R] [AddCommGroup U] [Module k U] (s : U →ₗ[k] R)
      (J : Submodule k R), Function.Injective s →
      (∀ u v, s u ^ 3 - s v ^ 3 ∈ J → s u ^ 3 - s v ^ 3 = 0) →
      (∀ u v, s u ^ 2 * s v ∈ J → s u ^ 2 * s v = 0) →
      (∀ u v, ((J.mkQ (s u ^ 3) = J.mkQ (s v ^ 3)) ↔ (∃ a : k, a^3 = 1 ∧ v = a • u))) ∧
        (∀ u, u ≠ 0 → Function.Injective (fun v => J.mkQ (s u ^ 2 * s v)))) := by
  intro k R U _ _ _ _ _ _ _ s J hs hc ht
  have hq (x y : R) (h : J.mkQ x = J.mkQ y) : x - y ∈ J :=
    (Submodule.Quotient.eq J).mp h
  constructor
  · intro u v
    constructor
    · intro h
      have hcub := hc u v (hq _ _ h)
      have hd : (X^2 + X + 1 : Polynomial k).degree = 2 := by compute_degree!
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X^2 + X + 1 : Polynomial k)
        (by rw [hd]; norm_num)
      have eq : a^2 + a + 1 = 0 := by simpa [Polynomial.IsRoot] using ha
      have pow : a^3 = 1 := by linear_combination (a-1) * eq
      let A := algebraMap k R a
      have e : A^2 + A + 1 = 0 := by simpa [A] using congrArg (algebraMap k R) eq
      have p : A^3 = 1 := by simpa [A] using congrArg (algebraMap k R) pow
      have prod : (s v-s u)*(s v-A*s u)*(s v-A^2*s u) = 0 := by
        linear_combination -hcub + (s u^2*s v - s u*s v^2)*e +
          (s u^2*s v - s u^3)*p
      rcases mul_eq_zero.mp prod with f | f
      · rcases mul_eq_zero.mp f with g | g
        · exact ⟨1, one_pow _, by rw [one_smul]; exact hs (sub_eq_zero.mp g)⟩
        · refine ⟨a, pow, hs ?_⟩
          rw [map_smul, Algebra.smul_def]
          exact sub_eq_zero.mp g
      · refine ⟨a^2, by rw [← pow_mul, Nat.mul_comm, pow_mul, pow, one_pow], hs ?_⟩
        rw [map_smul, Algebra.smul_def, map_pow]
        exact sub_eq_zero.mp f
    · rintro ⟨a, ha, rfl⟩
      rw [map_smul, Algebra.smul_def, mul_pow, ← map_pow (algebraMap k R) a 3, ha, map_one, one_mul]
  · intro u hu v w hv
    have hsu : s u ≠ 0 := fun h => hu (hs (h.trans (map_zero s).symm))
    have h : s u ^ 2 * s (v-w) ∈ J := by
      rw [map_sub, mul_sub]
      exact hq _ _ hv
    have hzero := (mul_eq_zero.mp (ht u (v-w) h)).resolve_left (pow_ne_zero _ hsu)
    exact sub_eq_zero.mp (hs (hzero.trans (map_zero s).symm))
