import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi

theorem Conjectures.LanglandsBridges.PureVertexKummerRecovery : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (n : ℕ)
      (M : ℕ → Type*) [∀ m, Monoid (M m)]
      (a b c i r u p : ∀ m, M m),
      (∀ m : ℕ, (58*n < m →
        r m * i m = a m ∧ p m * u m = b m ∧
        b m * i m = i m ∧ i m * a m = i m ∧ c m * u m = u m ∧
        a m * r m = r m ∧ p m * c m = p m)) →
      let inc := fun m => u m * i m
      let ret := fun m => r m * p m
      (∀ m, (58*n < m →
        ret m * inc m = a m ∧ c m * inc m = inc m ∧
        inc m * a m = inc m ∧ a m * ret m = ret m ∧ ret m * c m = ret m)) ∧
      ∀ (t : ℤ → ℕ) (v f g : ℕ → ℤ → ℕ),
        let D := fun (m : ℕ) (j : ℤ) => Fin (t j) → (Fin m → Fin 248) → E
        let V := fun (m : ℕ) (j : ℤ) => Fin (v m j) → E
        let F := fun (m : ℕ) (j : ℤ) => Fin (f m j) → E
        let G := fun (m : ℕ) (j : ℤ) => Fin (g m j) → E
        ∀ (H : ∀ m j, M m →* Module.End E (V m j))
          (A : ∀ m j, D m j →ₗ[E] V m (j+1))
          (R : ∀ m j, D m j →ₗ[E] F m j)
          (S : ∀ m j, D m j →ₗ[E] G m j),
          (∀ m j, (58*n < m → Function.Injective (A m j) ∧
            (H m (j+1) (a m)).comp (A m j) = A m j)) →
          (∀ j : ℤ, ∃ N : ℕ, ∀ m : ℕ, (N ≤ m → 58*n < m →
            Function.Bijective (R m j) ∧ Function.Bijective (S m j))) →
          ∀ j : ℤ, ∃ N : ℕ, ∀ m : ℕ, (N ≤ m → 58*n < m ∧
            ∃ (α : F m j →ₗ[E] V m (j+1)) (β : G m j →ₗ[E] V m (j+1)),
              Function.Injective α ∧ Function.Injective β ∧
              α.comp (R m j) = (H m (j+1) (inc m)).comp (A m j) ∧
              β.comp (S m j) = α.comp (R m j) ∧
              LinearMap.range α = LinearMap.range β ∧
              LinearMap.range α ≤ LinearMap.range (H m (j+1) (c m)) ∧
              Module.finrank E ↥(LinearMap.range α) = 248 ^ m * t j)) := by
  classical
  intro E _ _ n M _ a b c i r u p hrel inc ret
  have halg : ∀ m, 58 * n < m →
      ret m * inc m = a m ∧ c m * inc m = inc m ∧
      inc m * a m = inc m ∧ a m * ret m = ret m ∧ ret m * c m = ret m := by
    intro m hm
    obtain ⟨hri, hpu, hbi, hia, hcu, har, hpc⟩ := hrel m hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ret, inc]
      calc r m * p m * (u m * i m)
          = r m * ((p m * u m) * i m) := by simp only [mul_assoc]
        _ = r m * (b m * i m) := by rw [hpu]
        _ = r m * i m := by rw [hbi]
        _ = a m := hri
    · dsimp only [inc]
      rw [← mul_assoc, hcu]
    · dsimp only [inc]
      rw [mul_assoc, hia]
    · dsimp only [ret]
      rw [← mul_assoc, har]
    · dsimp only [ret]
      rw [mul_assoc, hpc]
  refine ⟨halg, ?_⟩
  intro t v f g D V F G H A R S hA hRS j
  obtain ⟨N0, hN0⟩ := hRS j
  refine ⟨max N0 (58 * n + 1), ?_⟩
  intro m hm
  have hm0 : N0 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 58 * n < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hm)
  refine ⟨hm1, ?_⟩
  obtain ⟨hRbij, hSbij⟩ := hN0 m hm0 hm1
  obtain ⟨hAinj, hAa⟩ := hA m j hm1
  obtain ⟨hretinc, hcinc, _, _, _⟩ := halg m hm1
  let eR : D m j ≃ₗ[E] F m j := LinearEquiv.ofBijective (R m j) hRbij
  let eS : D m j ≃ₗ[E] G m j := LinearEquiv.ofBijective (S m j) hSbij
  let M0 : D m j →ₗ[E] V m (j + 1) := (H m (j + 1) (inc m)).comp (A m j)
  have hM0_inj : Function.Injective M0 := by
    intro x1 x2 h12
    have h1 := congrArg (H m (j + 1) (ret m)) h12
    have hcomp : ∀ x : D m j, H m (j + 1) (ret m) (M0 x) = A m j x := by
      intro x
      dsimp only [M0]
      change (H m (j + 1) (ret m) * H m (j + 1) (inc m)) (A m j x) = A m j x
      rw [← map_mul, hretinc]
      exact LinearMap.congr_fun hAa x
    rw [hcomp, hcomp] at h1
    exact hAinj h1
  let α : F m j →ₗ[E] V m (j + 1) := M0.comp eR.symm.toLinearMap
  let β : G m j →ₗ[E] V m (j + 1) := M0.comp eS.symm.toLinearMap
  have hα_inj : Function.Injective α := hM0_inj.comp eR.symm.injective
  have hβ_inj : Function.Injective β := hM0_inj.comp eS.symm.injective
  have hαR : α.comp (R m j) = M0 := by
    apply LinearMap.ext; intro x
    change M0 (eR.symm (eR x)) = M0 x
    rw [LinearEquiv.symm_apply_apply]
  have hβS : β.comp (S m j) = α.comp (R m j) := by
    rw [hαR]
    apply LinearMap.ext; intro x
    change M0 (eS.symm (eS x)) = M0 x
    rw [LinearEquiv.symm_apply_apply]
  have hrange_α : LinearMap.range α = LinearMap.range M0 := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr eR.symm.surjective, Submodule.map_top]
  have hrange_β : LinearMap.range β = LinearMap.range M0 := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr eS.symm.surjective, Submodule.map_top]
  have hrange_le : LinearMap.range α ≤ LinearMap.range (H m (j + 1) (c m)) := by
    rw [hrange_α]
    rintro _ ⟨x, rfl⟩
    refine ⟨M0 x, ?_⟩
    dsimp only [M0]
    change (H m (j + 1) (c m) * H m (j + 1) (inc m)) (A m j x) = H m (j + 1) (inc m) (A m j x)
    rw [← map_mul, hcinc]
  have hfinrank : Module.finrank E ↥(LinearMap.range α) = 248 ^ m * t j := by
    rw [hrange_α, LinearMap.finrank_range_of_inj hM0_inj]
    dsimp only [D]
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact ⟨α, β, hα_inj, hβ_inj, hαR, hβS, hrange_α.trans hrange_β.symm, hrange_le, hfinrank⟩
