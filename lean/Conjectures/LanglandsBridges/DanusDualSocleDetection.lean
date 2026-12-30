import Mathlib

theorem Conjectures.LanglandsBridges.DanusDualSocleDetection : (by
  classical
  exact
    ∀ (k R I V : Type) [Field k] [CommRing R] [Algebra k R] [Fintype I]
      [FiniteDimensional k R] [AddCommGroup V] [Module k V] [Module R V]
      [IsScalarTower k R V] [FiniteDimensional k V] (m : Ideal R) (ε : R →ₐ[k] k)
      (F : (I → Module.Dual k R) →ₗ[k] V),
      IsNilpotent m → RingHom.ker ε.toRingHom = m →
      (∀ a x, F (fun i => (x i).comp (Algebra.lmul k R a)) = a • F x) →
      (∀ c : I → k, F (fun i => c i • ε.toLinearMap) = 0 → c = 0) →
      Function.Injective F ∧ Fintype.card I * Module.finrank k R ≤ Module.finrank k V) := by
  classical
  intro k R I V _ _ _ _ _ _ _ _ _ _ m ε F hn hk hf htest
  have inj : Function.Injective F := by
    suffices hz : ∀ x, F x = 0 → x = 0 by
      intro x y h
      exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub, h, sub_self]))
    intro x hx
    have aux (n : ℕ) (hh : ∀ a ∈ m^n, ∀ i, x i a = 0) : x = 0 := by
      induction n with
      | zero =>
        funext i
        apply LinearMap.ext
        intro a
        exact hh a (by simp) i
      | succ n ih =>
        apply ih
        intro a ha i
        have ee : (fun j => (x j).comp (Algebra.lmul k R a)) =
            (fun j => x j a • ε.toLinearMap) := by
          funext j
          apply LinearMap.ext
          intro y
          change x j (a*y) = x j a * ε y
          have hy : y - ε y • (1 : R) ∈ m := by
            rw [← hk, RingHom.mem_ker]
            change ε (y - ε y • (1 : R)) = 0
            rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
          have he := hh (a * (y - ε y • (1 : R)))
            (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hy) j
          rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul] at he
          exact (sub_eq_zero.mp he).trans (mul_comm _ _)
        have hzero : F (fun j => x j a • ε.toLinearMap) = 0 := by
          rw [← ee, hf, hx, smul_zero]
        exact congrFun (htest (fun j => x j a) hzero) i
    obtain ⟨n,hn⟩ := hn
    apply aux n
    intro a ha i
    rw [hn] at ha
    change a = 0 at ha
    rw [ha, map_zero]
  refine ⟨inj, ?_⟩
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi_fintype, Module.Dual, Module.finrank_linearMap] using hd
