import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.DiagonalCorrection
import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.RemoveDiagonal
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem scaleTruncated (a D : Module.End ℂ V) (z : ℂ)
    (h : a * D = (z • D) * a) (n : ℕ) (t : ℂ) :
    a * truncated n D t = truncated n D (z*t) * a := by
  unfold truncated
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hp : a * D^i = (z • D)^i * a := SemiconjBy.pow_right h i
  rw [mul_smul_comm, hp, smul_pow, smul_mul_assoc, smul_smul, smul_mul_assoc]
  congr 1
  rw [mul_pow]
  ring

theorem scaleFull (ρ : SL →* Module.End ℂ V) (a E F : Module.End ℂ V)
    (n : ℕ) (z : ℂˣ)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t)
    (he : a * E = ((z : ℂ)^2 • E) * a)
    (hf : a * F = ((↑z⁻¹ : ℂ)^2 • F) * a) (s : SL) :
    a * ρ s = ρ (diagonal z * s * (diagonal z)⁻¹) * a := by
  have hs : s ∈ Submonoid.closure (Set.range roots) := by rw [generate]; trivial
  induction hs using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨⟨b,t⟩,rfl⟩ := hg
    cases b
    · change a * ρ (lower t) = ρ (diagonal z * lower t * (diagonal z)⁻¹) * a
      rw [diagLower,hl,hl,scaleTruncated a F _ hf]
    · change a * ρ (upper t) = ρ (diagonal z * upper t * (diagonal z)⁻¹) * a
      rw [diagUpper,hu,hu,scaleTruncated a E _ he]
  | one => simp
  | mul g h _ _ hg hh =>
    rw [show diagonal z * (g*h) * (diagonal z)⁻¹ =
      (diagonal z * g * (diagonal z)⁻¹) * (diagonal z * h * (diagonal z)⁻¹) by group,
      map_mul ρ g h, ← mul_assoc, hg, mul_assoc, hh, map_mul ρ (diagonal z * g * (diagonal z)⁻¹) (diagonal z * h * (diagonal z)⁻¹)]
    exact (mul_assoc _ _ _).symm

theorem correctedParameter {W : Type} [Group W] (r : W →* (Module.End ℂ V)ˣ)
    (z : W →* ℂˣ) (ρ : SL →* Module.End ℂ V) (E F : Module.End ℂ V) (n : ℕ)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t)
    (he : ∀ w, (r w).val * E = ((z w : ℂ)^2 • E) * (r w).val)
    (hf : ∀ w, (r w).val * F = ((↑(z w)⁻¹ : ℂ)^2 • F) * (r w).val) :
    ∃! ψ : W × SL →* (Module.End ℂ V)ˣ,
      (∀ s, ψ (1,s) = ρ.toHomUnits s) ∧ (∀ w, ψ (w,diagonal (z w)) = r w) := by
  apply removeDiagonal r ρ.toHomUnits (diagonal.comp z)
  intro w s
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Units.ext
  exact scaleFull ρ (r w).val E F n (z w) hu hl (he w) (hf w) s

end
end ResearchSupport.Defs.Ramanujan.Integration
