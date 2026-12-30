import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusInertiaCongruenceTower : (by
  classical
  exact
    ∀ (G k : Type) [Group G] [Finite G] [Field k] (p n : ℕ) [Fact p.Prime] [CharP k p]
      (H : ℕ → Subgroup G) (c : ∀ i, H i →* Multiplicative k),
      H n = ⊥ → (∀ i < n, (c i).ker.map (H i).subtype = H (i+1)) →
      IsPGroup p (H 0)) := by
  intro G k _ _ _ p n _ _ H c hn he
  intro x
  have go (i) (hi : i ≤ n) : (x.val)^(p^i) ∈ H i := by
    induction i with
    | zero => simpa using x.property
    | succ i ih =>
      have hx := ih (by omega)
      rw [← he i hi,pow_succ,pow_mul]
      refine ⟨(⟨_,hx⟩ : H i)^p,?_,rfl⟩
      apply MonoidHom.mem_ker.mpr
      rw [map_pow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow,toAdd_one,nsmul_eq_mul,CharP.cast_eq_zero k p,zero_mul]
  refine ⟨n,Subtype.ext ?_⟩
  have u := go n le_rfl
  rw [hn,Subgroup.mem_bot] at u
  exact u
