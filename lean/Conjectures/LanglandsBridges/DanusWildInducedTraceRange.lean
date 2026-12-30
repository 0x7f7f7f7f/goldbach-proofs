import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Finite

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusWildInducedTraceRange : (by
  classical
  exact
    ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
      (M : Type) [AddCommGroup M] [DistribMulAction H M],
      let E := {f : G → M | ∀ h : H, ∀ g, f (h.val * g) = h • f g}
      (Set.range (fun f : E => ∑ g : G, f.val g)) =
        Set.range (fun m : M => ∑ h : H, h • m)) := by
  classical
  intro G _ _ H _ M _ _ E
  let Q := G ⧸ H
  let π : G → Q := fun g => (QuotientGroup.mk g⁻¹ : G ⧸ H)
  let r : Q → G := fun q => (Quotient.out q)⁻¹
  have hr (q : Q) : π (r q) = q := by
    change (QuotientGroup.mk ((Quotient.out q)⁻¹)⁻¹ : G ⧸ H) = q
    rw [inv_inv]
    exact QuotientGroup.out_eq' q
  let _ : Fintype Q := Fintype.ofSurjective π (fun q => ⟨r q, hr q⟩)
  have hp (h : H) (g : G) : π (h.val * g) = π g := by
    change (((h.val * g)⁻¹ : G) : G ⧸ H) = (g⁻¹ : G)
    rw [mul_inv_rev]
    exact QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property)
  have hh (g : G) : g * (r (π g))⁻¹ ∈ H := by
    have he : π g = π (r (π g)) := (hr _).symm
    have he' : (g⁻¹)⁻¹ * (r (π g))⁻¹ ∈ H := QuotientGroup.eq.mp he
    rwa [inv_inv] at he'
  let h (g : G) : H := ⟨_, hh g⟩
  have hmul (a : H) (g : G) : h (a.val * g) = a * h g := by
    apply Subtype.ext
    change a.val * g * (r (π (a.val * g)))⁻¹ = a.val * (g * (r (π g))⁻¹)
    rw [hp, mul_assoc]
  let e : Q × H ≃ G :=
    { toFun := fun p => p.2.val * r p.1
      invFun := fun g => (π g, h g)
      left_inv := by
        rintro ⟨q, a⟩
        apply Prod.ext
        · exact (hp a (r q)).trans (hr q)
        · apply Subtype.ext
          change a.val * r q * (r (π (a.val * r q)))⁻¹ = a.val
          rw [hp, hr, mul_inv_cancel_right]
      right_inv := by
        intro g
        change g * (r (π g))⁻¹ * r (π g) = g
        exact inv_mul_cancel_right _ _ }
  have total (f : E) : (∑ g : G, f.val g) = ∑ a : H, a • (∑ q : Q, f.val (r q)) := by
    rw [← e.sum_comp f.val, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => f.property a (r q)
  ext m
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (total f).symm⟩
  · rintro ⟨v, rfl⟩
    let z := π 1
    let f : E := ⟨fun g => h g • (if π g = z then v else 0), by
      intro a g
      dsimp only
      rw [hp, hmul, mul_smul]⟩
    have hval (q : Q) : f.val (r q) = if q = z then v else 0 := by
      have Hq : h (r q) = 1 := by
        apply Subtype.ext
        change r q * (r (π (r q)))⁻¹ = 1
        rw [hr, mul_inv_cancel]
      change h (r q) • (if π (r q) = z then v else 0) = _
      rw [hr, Hq, one_smul]
    refine ⟨f, ?_⟩
    change (∑ g : G, f.val g) = ∑ a : H, a • v
    rw [total]
    simp [hval]
