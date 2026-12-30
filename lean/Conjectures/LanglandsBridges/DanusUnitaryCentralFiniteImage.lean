import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusUnitaryCentralFiniteImage : (by
  classical
  exact
    ∀ (G : Type) [Group G] (d : G →* Multiplicative ℤ)
      (c : G →* G) (χ : G →* ℂˣ),
      (∀ x, d (c x) = d x) → (∀ x, χ (c x) = (χ x)⁻¹) →
      (Set.range (fun x : d.ker => χ x.val)).Finite → (Set.range χ).Finite) := by
  classical
  intro G _ d c χ hdc hχc hfin
  let S : Set ℂˣ := Set.range (fun x : d.ker => χ x.val)
  have hsq_mem : ∀ x : G, (χ x) ^ 2 ∈ S := by
    intro x
    have hxker : x * (c x)⁻¹ ∈ d.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hdc x, mul_inv_cancel]
    refine ⟨⟨x * (c x)⁻¹, hxker⟩, ?_⟩
    simp only [map_mul, map_inv, hχc x, inv_inv, sq]
  have hfibre_fin : ∀ u : ℂˣ, ({ v : ℂˣ | v ^ 2 = u }).Finite := by
    intro u
    by_cases hne : ({ v : ℂˣ | v ^ 2 = u }).Nonempty
    · obtain ⟨v0, hv0⟩ := hne
      have hsub : { v : ℂˣ | v ^ 2 = u } ⊆ ({v0, -v0} : Set ℂˣ) := by
        intro v hv
        have hsq : (v.val : ℂ) ^ 2 = (v0.val : ℂ) ^ 2 := by
          have h1 : ((v ^ 2 : ℂˣ) : ℂ) = (u : ℂ) := congr_arg Units.val hv
          have h2 : ((v0 ^ 2 : ℂˣ) : ℂ) = (u : ℂ) := congr_arg Units.val hv0
          simpa [sq] using h1.trans h2.symm
        have hfac : (v.val - v0.val) * (v.val + v0.val) = 0 := by
          calc (v.val - v0.val) * (v.val + v0.val) = v.val ^ 2 - v0.val ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left
          exact Units.ext (sub_eq_zero.mp h1)
        · right
          apply Units.ext
          have : v.val = -v0.val := eq_neg_of_add_eq_zero_left h2
          simpa using this
      exact (Set.toFinite ({v0, -v0} : Set ℂˣ)).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty
  have hcov : Set.range χ ⊆ ⋃ u ∈ S, { v : ℂˣ | v ^ 2 = u } := by
    rintro v ⟨x, rfl⟩
    exact Set.mem_biUnion (hsq_mem x) rfl
  exact (Set.Finite.biUnion hfin fun u _ => hfibre_fin u).subset hcov
