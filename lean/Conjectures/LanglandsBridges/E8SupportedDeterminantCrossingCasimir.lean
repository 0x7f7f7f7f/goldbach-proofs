import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SupportedCasimir

-- Of the 120 positive roots, 56 contribute one and a single one contributes four.
theorem weight_sum (E : Type) [Field E] [CharZero E] :
    (∑ j : Fin 120, (if j.val < 63 then (0 : E)
      else if j.val < 119 then 1 else 2)^2) = (60 : E) := by
  let f (j : ℕ) : E := (if j < 63 then (0 : E) else if j < 119 then 1 else 2)^2
  have h₀ : (∑ j ∈ Finset.range 63, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f,Finset.mem_range.mp hj]
  have h₁ : (∑ j ∈ Finset.range 56, f (63+j)) = (56 : E) := by
    calc
      _ = ∑ _j ∈ Finset.range 56, (1 : E) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        simp [f,show ¬63+j < 63 by omega,show 63+j < 119 by omega]
      _ = _ := by simp
  change (∑ j : Fin 120, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f, show 120 = (63+56)+1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_add, h₀, h₁]
  norm_num [f]

end SupportedCasimir

theorem Conjectures.LanglandsBridges.E8SupportedDeterminantCrossingCasimir : (by
  classical
  exact
    ∀ (E V : Type) [Field E] [CharZero E] [AddCommGroup V] [Module E V]
      [FiniteDimensional E V],
      let D := Module.End E V
      let F := Module.Dual E D
      let H := F →ₗ[E] D
      let comm := fun x : D => (LinearMap.mulLeft E x - LinearMap.mulRight E x)
      ∀ (ad : V →ₗ[E] D) (B : V ≃ₗ[E] Module.Dual E V) (r : D →ₗ[E] V),
        let π : F →ₗ[E] V := B.symm.toLinearMap.comp (Module.Dual.transpose ad)
        let Ω : H := ad.comp π
        let deriv := fun z : D =>
          ∀ x y, z (ad x y) = ad (z x) y + ad x (z y)
        Module.finrank E V = 248 →
        (∀ x, r (ad x) = x) →
        (∀ x y, ad (ad x y) = comm (ad x) (ad y)) →
        (∀ x y z, B (ad x y) z = -B y (ad x z)) →
        (∀ z : D, deriv z → ∃ x, z = ad x) →
        (∀ z : D, (∀ x y, z (ad x y) = ad x (z y)) →
          ∃ c : E, ∀ y, z y = c • y) →
        ∀ (X Y : H) (μ : F),
          (∀ a b : F, a (X b) = b (Y a)) →
          (∀ b, deriv (X b)) → (∀ a, deriv (Y a)) →
          (∀ x b, comm (ad x) (X b) + X (b.comp (comm (ad x))) = 0) →
          μ (Ω μ) = 2 →
          (60 : E) * μ (X μ) +
            2 * (∑ j : Fin 120, (if j.val < 63 then (0 : E)
              else if j.val < 119 then 1 else 2)^2) = 0 →
          X = -Ω ∧
          ∀ (p q : ℕ) (M N Z : Type) [AddCommGroup M] [Module E M]
            [AddCommGroup N] [Module E N] [AddCommGroup Z] [Module E Z]
            (res : Fin p → Fin q → M →ₗ[E] N)
            (slot : Fin p → Fin q → H →ₗ[E] N)
            (realize : M →ₗ[E] Z)
            (cup : M) (gy : Fin p → Fin q → M),
            (∀ a : M, (∀ i j, res i j a = 0) → a = 0) →
            (∀ i j, res i j cup = slot i j X) →
            (∀ i j u v, res i j (gy u v) =
              if i = u ∧ j = v then slot i j Ω else 0) →
            cup = -(∑ i, ∑ j, gy i j) ∧
              realize cup = -(∑ i, ∑ j, realize (gy i j))) := by
  classical
  intro E V _ _ _ _ _ D F H comm ad B r π Ω deriv _ split bracket invB inner schur
    X Y μ transpose xder yder equivariant normal balance
  have adInj : Function.Injective ad := Function.LeftInverse.injective (show Function.LeftInverse r ad from split)
  have pair (b : F) (y : V) : B (π b) y = b (ad y) := by
    change B (B.symm (Module.Dual.transpose ad b)) y = _
    rw [B.apply_symm_apply]
    rfl
  let lift : V →ₗ[E] F := (Module.Dual.transpose r).comp B.toLinearMap
  have section_eq (y : V) : π (lift y) = y := by
    apply B.injective
    apply LinearMap.ext
    intro z
    rw [pair]
    change B y (r (ad z)) = _
    rw [split]
  -- The transposed contraction is inner, so the first contraction factors through π.
  have through (b b' : F) (eq : π b = π b') : X b = X b' := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff E _).mp
    intro a
    obtain ⟨z,hz⟩ := inner _ (yder a)
    rw [map_sub, transpose, transpose, hz, ← pair, ← pair, eq, sub_self]
  let t : D := r.comp (X.comp lift)
  have factor (b : F) : ad (t (π b)) = X b := by
    change ad (r (X (lift (π b)))) = X b
    rw [through _ b (section_eq _)]
    obtain ⟨z,hz⟩ := inner _ (xder b)
    rw [hz,split]
  have dual_comm (x : V) (b : F) : π (b.comp (comm (ad x))) = -(ad x (π b)) := by
    apply B.injective
    apply LinearMap.ext
    intro y
    rw [pair, LinearMap.comp_apply, ← bracket, map_neg, LinearMap.neg_apply, invB, pair, neg_neg]
  have intertwines (x y : V) : t (ad x y) = ad x (t y) := by
    apply adInj
    have hx := equivariant x (lift y)
    rw [← factor, ← factor ((lift y).comp (comm (ad x))), dual_comm, section_eq,
      map_neg, map_neg, ← bracket, ← sub_eq_add_neg] at hx
    exact (sub_eq_zero.mp hx).symm
  obtain ⟨c, hc⟩ := schur t intertwines
  have scale (b : F) : X b = c • Ω b := by
    rw [← factor, hc, map_smul]
    rfl
  rw [SupportedCasimir.weight_sum, scale, map_smul, smul_eq_mul, normal] at balance
  have hc' : c = -1 := by linear_combination balance / 120
  have hX : X = -Ω := by
    apply LinearMap.ext
    intro b
    rw [scale, hc', neg_one_smul, LinearMap.neg_apply]
  refine ⟨hX, ?_⟩
  intro p q M N Z _ _ _ _ _ _ res slot realize cup gy jointly hcup hgy
  have hsum : cup = -(∑ i, ∑ j, gy i j) := by
    apply sub_eq_zero.mp
    apply jointly
    intro i j
    rw [map_sub, hcup, hX, map_neg, map_neg, map_sum]
    simp [map_sum, hgy, ite_and]
  exact ⟨hsum, by rw [hsum, map_neg, map_sum]; simp_rw [map_sum]⟩
