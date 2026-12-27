import Mathlib
namespace ResearchSupport.Defs.Ramanujan
noncomputable section

variable {W A : Type} [Group W] [Ring A] [Algebra ℂ A]

/-- Matrix realization of the twisted Weil eigenspace inside a given
dual Lie algebra L. No restriction on the inertia image is imposed here. -/
def monodromySpace (L : Submodule ℂ A) (ρ : W →* Aˣ) (ν : W →* ℂˣ) :
    Submodule ℂ A :=
  { add_mem' := by
      rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
      exact ⟨L.add_mem hx hy, fun w => by rw [mul_add, add_mul, ex w, ey w, smul_add]⟩
    carrier := {N | N ∈ L ∧ ∀ w, (ρ w : A) * N * (↑(ρ w)⁻¹ : A) = (ν w : ℂ) • N}
    zero_mem' := ⟨L.zero_mem, by simp⟩
    smul_mem' := by
      rintro c x ⟨hx,ex⟩
      exact ⟨L.smul_mem c hx, fun w => by
        rw [mul_smul_comm, smul_mul_assoc, ex w, smul_comm]⟩ }

theorem scaledNilpotent [Module.Finite ℂ A] (g : Aˣ) (N : A) (z : ℂ)
    (hz : 0 < ‖z‖) (hlt : ‖z‖ < 1)
    (h : (g : A) * N * (↑g⁻¹ : A) = z • N) : IsNilpotent N := by
  let T : Module.End ℂ A := LinearMap.mulLeftRight ℂ ((g : A), (↑g⁻¹ : A))
  have hs (k : ℕ) : T (N ^ k) = z ^ k • N ^ k := by
    change (g : A) * N ^ k * (↑g⁻¹ : A) = _
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = ((g : A) * N ^ k * (↑g⁻¹ : A)) * ((g : A) * N * (↑g⁻¹ : A)) := by
          simp [mul_assoc]
        _ = _ := by rw [ih, h, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hi : Function.Injective (fun k : ℕ => z ^ k) := by
    intro k l e
    apply (pow_right_strictAnti₀ hz hlt).injective
    simpa only [norm_pow] using congrArg norm e
  by_contra hn
  have li := T.eigenvectors_linearIndependent' _ hi (fun k => N ^ k)
    (fun k => ⟨Module.End.mem_eigenspace_iff.mpr (hs k), fun e => hn ⟨k,e⟩⟩)
  let : Finite ℕ := li.finite
  exact not_finite ℕ

theorem monodromyNilpotent [Module.Finite ℂ A] {L : Submodule ℂ A}
    {ρ : W →* Aˣ} {ν : W →* ℂˣ} (F : W) (hF : ‖(ν F : ℂ)‖ < 1)
    (N : monodromySpace L ρ ν) : IsNilpotent (N : A) :=
  scaledNilpotent (ρ F) N (ν F) (norm_pos_iff.mpr (Units.ne_zero _)) hF (N.property.2 F)

end
end ResearchSupport.Defs.Ramanujan
