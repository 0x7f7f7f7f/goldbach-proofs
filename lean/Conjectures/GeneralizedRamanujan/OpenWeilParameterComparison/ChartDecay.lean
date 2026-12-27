import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LowerChart
namespace ResearchSupport.Defs.Ramanujan.Integration
open Filter
open scoped Topology
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {W : Type} [Group W]

def BoundedAdjoint (B : W →* Aˣ) : Prop :=
  ∀ (x : A) (l : A →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ w, ‖l (conjMap (B w) x)‖ ≤ C

theorem boundedFromCompact {H : Type} [TopologicalSpace H] (B : W →* Aˣ)
    (j : W → H) (hk : IsCompact (closure (Set.range j)))
    (ha : ∀ (x : A) (l : A →ₗ[ℂ] ℂ), ∃ f : H → ℂ, Continuous f ∧
      ∀ w, f (j w) = l (conjMap (B w) x)) : BoundedAdjoint B := by
  intro x l
  obtain ⟨f,hf,h⟩ := ha x l
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun w => by rw [← h]; exact hC _ (subset_closure (Set.mem_range_self w))⟩

theorem chartDecay [Module.Finite ℂ A] (B : W →* Aˣ) (hb : BoundedAdjoint B)
    (a : ℕ → W) (s : ℕ → ℂ) (hs : Tendsto s atTop (𝓝 0))
    (p : ℂ → A) (hp : ∀ l : A →ₗ[ℂ] ℂ, ContinuousAt (fun t => l (p t)) 0)
    (l : A →ₗ[ℂ] ℂ) :
    Tendsto (fun n => l ((s n)^2 • conjMap (B (a n)) (p (s n)))) atTop (𝓝 0) := by
  let b := Module.finBasis ℂ A
  have eq (n : ℕ) : l ((s n)^2 • conjMap (B (a n)) (p (s n))) =
      ∑ i, ((s n)^2 * b.coord i (p (s n))) * l (conjMap (B (a n)) (b i)) := by
    conv => lhs; rw [← b.sum_repr (p (s n))]
    rw [map_sum,Finset.smul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,smul_eq_mul,mul_assoc]
    rfl
  simp_rw [eq]
  have hi (i : Fin (Module.finrank ℂ A)) :
      Tendsto (fun n => ((s n)^2 * b.coord i (p (s n))) * l (conjMap (B (a n)) (b i)))
        atTop (𝓝 0) := by
    have hz : Tendsto (fun n => (s n)^2 * b.coord i (p (s n))) atTop (𝓝 0) := by
      simpa using! (hs.pow 2).mul ((hp (b.coord i)).tendsto.comp hs)
    obtain ⟨C,hC⟩ := hb (b i) l
    exact hz.zero_mul_isBoundedUnder_le (g := fun n => l (conjMap (B (a n)) (b i)))
      (isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall fun n => hC (a n)))
  simpa using! tendsto_finsetSum Finset.univ (fun i _ => hi i)

end
end ResearchSupport.Defs.Ramanujan.Integration
