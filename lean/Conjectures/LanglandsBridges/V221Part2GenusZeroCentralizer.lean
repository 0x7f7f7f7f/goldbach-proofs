import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.DenseEmbedding

private theorem gz_commute {Γ H : Type} [Group Γ] [TopologicalSpace Γ]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (x : Γ) (ρ : Γ →* H) (hd : Dense (Set.range (fun n : ℤ => x ^ n)))
    (hρ : Continuous ρ) (z : H) (hz : Commute z (ρ x)) :
    ∀ a, Commute z (ρ a) := by
  have hd' : DenseRange (fun n : ℤ => x ^ n) := hd
  have he : (fun a : Γ => z * ρ a) = (fun a : Γ => ρ a * z) := by
    apply hd'.equalizer (continuous_const.mul hρ) (hρ.mul continuous_const)
    funext n
    change z * ρ (x ^ n) = ρ (x ^ n) * z
    rw [map_zpow]
    exact (hz.zpow_right n).eq
  exact fun a => congrFun he a
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V221Part2GenusZeroCentralizer : (by
  classical
  exact
    (∀ (Γ H k : Type)
      [Group Γ] [TopologicalSpace Γ]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [Field k] [Infinite k]
      (x : Γ) (ρ : Γ →* H) (N : Subgroup H),
      Dense (Set.range (fun n : ℤ => x ^ n)) → Continuous ρ →
      (∃ d : ℕ, 0 < d ∧ (ρ x) ^ d ∈ N) →
      ((∃ m : ℕ, 0 < m ∧ (ρ x) ^ m = 1) →
        ∃ (r : ℕ) (σ : Equiv.Perm (Fin r)) (t : (Fin r → kˣ) →* H),
          0 < r ∧ Function.Injective t ∧
          (∀ u, t u ∈ N) ∧
          ∀ u, ρ x * t u * (ρ x)⁻¹ = t (u ∘ σ)) →
      {z : H | z ∈ N ∧ ∀ a, Commute z (ρ a)}.Infinite) ∧
    (∀ (g : ℕ) (v : ℕ), g ≠ 0 → 0 < v →
      1 ≤ g ∧ 0 < 2*(g:ℤ)-2+(v:ℤ)) ∧
    ∀ (g : ℕ) (I : Type) [Fintype I] [Nonempty I] (d : I → ℕ),
      (∀ i, 0 < d i) →
      ∃ N : ℕ, 0 < N ∧
        ∀ m : I → ℕ, ((∀ i, N ≤ m i) →
          0 < 2*(g:ℤ)-2 + ∑ i, (m i:ℤ)*(d i:ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ H k _ _ _ _ _ _ _ _ x ρ N hd hρ hN ht
    by_cases hfin : IsOfFinOrder (ρ x)
    · obtain ⟨r, σ, t, hr, hi, htN, he⟩ := ht (isOfFinOrder_iff_pow_eq_one.mp hfin)
      let S := ({0} : Set k)ᶜ
      letI : Infinite ↥S := (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
      let u : ↥S → Fin r → kˣ := fun c _ => Units.mk0 c.val (show c.val ≠ 0 from c.property)
      apply Set.infinite_of_injective_forall_mem (f := fun c => t (u c))
      · intro c b h
        apply Subtype.ext
        exact congrArg (fun w : kˣ => (w : k)) (congrFun (hi h) ⟨0, hr⟩)
      · intro c
        refine ⟨htN (u c), gz_commute x ρ hd hρ _ ?_⟩
        have hc : Commute (ρ x) (t (u c)) :=
          mul_inv_eq_iff_eq_mul.mp (he (u c))
        exact hc.symm
    · obtain ⟨d, hd0, hpow⟩ := hN
      have hp : Function.Injective (fun n : ℕ => (ρ x) ^ n) :=
        injective_pow_iff_not_isOfFinOrder.mpr hfin
      have hi : Function.Injective (fun n : ℕ => (ρ x) ^ (d*n)) := by
        intro i j hij
        exact Nat.eq_of_mul_eq_mul_left hd0 (hp hij)
      apply Set.infinite_of_injective_forall_mem hi
      intro n
      refine ⟨?_, gz_commute x ρ hd hρ _ ((Commute.refl (ρ x)).pow_left (d*n))⟩
      rw [pow_mul]
      exact N.pow_mem hpow n
  · intro g v hg hv
    constructor <;> omega
  · intro g I _ _ d hd
    refine ⟨3, by decide, ?_⟩
    intro m hm
    obtain ⟨i⟩ := ‹Nonempty I›
    have hsum : (m i : ℤ) * (d i : ℤ) ≤ ∑ j, (m j : ℤ) * (d j : ℤ) :=
      Finset.single_le_sum (f := fun j => (m j : ℤ) * (d j : ℤ))
        (fun j _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Finset.mem_univ i)
    have hle : (m i : ℤ) ≤ (m i : ℤ) * (d i : ℤ) := by
      have hd1 : (1 : ℤ) ≤ d i := by have := hd i; omega
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 (Int.natCast_nonneg (m i))
    have := hm i
    omega
