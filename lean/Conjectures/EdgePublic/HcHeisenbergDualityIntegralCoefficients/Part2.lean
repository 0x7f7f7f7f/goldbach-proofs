import Mathlib

namespace Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients

theorem part2 : (by
  classical
  exact (∀ (G R:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
   [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
   (ρ:G →* (R ≃ₗ[ℂ] R)),
   IsCompact (Set.univ:Set G) → (∀ v:R,IsOpen {g:G | ρ g v=v}) →
   (Set.range ρ).Finite ∧ ∀ g:G,∃ k:ℕ,0<k ∧ (ρ g)^k=1)) := by
  classical
  intro G R _ _ _ _ _ _ ρ hcomp hopen
  let b := Module.finBasis ℂ R
  have hker_open : IsOpen (ρ.ker : Set G) := by
    have hset : (ρ.ker : Set G) = ⋂ i, {g : G | ρ g (b i) = b i} := by
      ext g
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter]
      constructor
      · intro hg i
        change ρ g (b i) = b i
        rw [hg]
        rfl
      · intro hi
        have hlin : (ρ g).toLinearMap = LinearMap.id := b.ext (fun i => hi i)
        ext v
        exact LinearMap.congr_fun hlin v
    rw [hset]
    exact isOpen_iInter_of_finite (fun i => hopen (b i))
  have hU_open : ∀ g : G, IsOpen ((fun x : G => g⁻¹ * x) ⁻¹' (ρ.ker : Set G)) :=
    fun g => hker_open.preimage (continuous_const.mul continuous_id)
  have hcover : (Set.univ : Set G) ⊆ ⋃ g : G, (fun x : G => g⁻¹ * x) ⁻¹' (ρ.ker : Set G) := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    simp
  obtain ⟨S, hS⟩ := hcomp.elim_finite_subcover
    (fun g : G => (fun x : G => g⁻¹ * x) ⁻¹' (ρ.ker : Set G)) hU_open hcover
  have hrange_sub : Set.range ρ ⊆ ρ '' (S : Set G) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⋃ g ∈ S, (fun y : G => g⁻¹ * y) ⁻¹' (ρ.ker : Set G) := hS (Set.mem_univ x)
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hgS, hgker⟩
    have h1 : ρ (g⁻¹ * x) = 1 := hgker
    have h2 : ρ g = ρ x := by
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1
    exact ⟨g, hgS, h2⟩
  have hfin : (Set.range ρ).Finite := (S.finite_toSet.image ρ).subset hrange_sub
  refine ⟨hfin, ?_⟩
  intro g
  have : Finite (Set.range ρ) := hfin.to_subtype
  let f : ℕ → Set.range ρ := fun n => ⟨(ρ g) ^ n, ⟨g ^ n, map_pow ρ g n⟩⟩
  obtain ⟨m, n, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpow : (ρ g) ^ m = (ρ g) ^ n := congrArg Subtype.val hfeq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have hmn : m + (n - m) = n := Nat.add_sub_cancel' hlt.le
    rw [← hmn, pow_add] at hpow
    exact mul_left_cancel (hpow.symm.trans (mul_one _).symm)
  · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
    have hnm : n + (m - n) = m := Nat.add_sub_cancel' hgt.le
    rw [← hnm, pow_add] at hpow
    exact mul_left_cancel (hpow.trans (mul_one _).symm)

end Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients
