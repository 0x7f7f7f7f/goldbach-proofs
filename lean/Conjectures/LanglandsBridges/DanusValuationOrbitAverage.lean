import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Compactness.Compact

theorem Conjectures.LanglandsBridges.DanusValuationOrbitAverage : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [AddCommGroup V] [Module ℚ V] [TopologicalSpace V] [DiscreteTopology V]
      (ρ : Representation ℚ G V) (c : G → V),
      Continuous c → (∀ g h, c (g*h) = c g + ρ g (c h)) →
      ∃ S : Finset V, S.Nonempty ∧ (S : Set V) = Set.range c ∧
        let v := (S.card : ℚ)⁻¹ • ∑ x ∈ S, x
        ∀ g, c g = v - ρ g v) := by
  classical
  intro G V _ _ _ _ _ _ _ ρ c hcont hcoc
  have hfin : (Set.range c).Finite := (isCompact_range hcont).finite_of_discrete
  let S : Finset V := hfin.toFinset
  have hS_coe : (S : Set V) = Set.range c := hfin.coe_toFinset
  have hS_mem : ∀ x, x ∈ S ↔ ∃ h : G, c h = x := by
    intro x
    rw [hfin.mem_toFinset]
    rfl
  have hS_ne : S.Nonempty := ⟨c 1, (hS_mem (c 1)).mpr ⟨1, rfl⟩⟩
  refine ⟨S, hS_ne, hS_coe, ?_⟩
  dsimp only
  intro g
  have hsum : ∑ x ∈ S, (c g + ρ g x) = ∑ x ∈ S, x := by
    refine Finset.sum_bij (fun x _ => c g + ρ g x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h, rfl⟩ := (hS_mem x).mp hx
      rw [← hcoc g h]
      exact (hS_mem _).mpr ⟨g * h, rfl⟩
    · intro x1 _ x2 _ heq
      have h1 : ρ g x1 = ρ g x2 := add_left_cancel heq
      have h2 := congrArg (ρ g⁻¹) h1
      simpa [← mul_apply_eq_comp, ← map_mul] using h2
    · intro y hy
      obtain ⟨h, rfl⟩ := (hS_mem y).mp hy
      refine ⟨c (g⁻¹ * h), (hS_mem _).mpr ⟨g⁻¹ * h, rfl⟩, ?_⟩
      rw [← hcoc g (g⁻¹ * h), mul_inv_cancel_left]
    · intro x _
      rfl
  have hexpand : ∑ x ∈ S, (c g + ρ g x) = (S.card : ℚ) • c g + ρ g (∑ x ∈ S, x) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, map_sum]
  rw [hexpand] at hsum
  have hcard : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS_ne.card_pos)
  have hsmul : (S.card : ℚ)⁻¹ • ((S.card : ℚ) • c g + ρ g (∑ x ∈ S, x)) =
      (S.card : ℚ)⁻¹ • ∑ x ∈ S, x := congrArg ((S.card : ℚ)⁻¹ • ·) hsum
  rw [smul_add, smul_smul, inv_mul_cancel₀ hcard, one_smul, ← map_smul] at hsmul
  exact eq_sub_of_add_eq hsmul
