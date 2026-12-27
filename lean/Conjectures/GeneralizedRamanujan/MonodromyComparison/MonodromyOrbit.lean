import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromyLines

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {W A : Type} [Group W] [Ring A] [Algebra ℂ A]

/-- A principal open neighbourhood of N in the twisted space, contained in
the orbit under the subgroup of the dual group centralizing all Weil values. -/
def OpenMonodromy (J : Subgroup Aˣ) (L : Submodule ℂ A) (ρ : W →* Aˣ)
    (ν : W →* ℂˣ) (N : monodromySpace L ρ ν) : Prop :=
  ∃ p : MatrixPolynomial A, atMatrix p N ≠ 0 ∧
    ∀ B : monodromySpace L ρ ν, atMatrix p B ≠ 0 →
      ∃ g ∈ J, (∀ w, Commute g (ρ w)) ∧ (g : A) * (N : A) = (B : A) * (g : A)

theorem simultaneousMonodromy {J : Subgroup Aˣ} {L : Submodule ℂ A} {ρ : W →* Aˣ}
    {ν : W →* ℂˣ} {N M : monodromySpace L ρ ν}
    (hn : OpenMonodromy J L ρ ν N) (hm : OpenMonodromy J L ρ ν M) :
    ∃ g ∈ J, (∀ w, Commute g (ρ w)) ∧ (g : A) * (N : A) = (M : A) * (g : A) := by
  obtain ⟨p,hp,hx⟩ := hn
  obtain ⟨q,hq,hy⟩ := hm
  obtain ⟨t,ht,hu⟩ := meetOnLines p q N M N M hp hq
  let B := (1-t) • N + t • M
  obtain ⟨x,hxj,hxc,ex⟩ := hx B ht
  obtain ⟨y,hyj,hyc,ey⟩ := hy B hu
  refine ⟨y⁻¹ * x,J.mul_mem (J.inv_mem hyj) hxj,
    fun w => ((hyc w).inv_left).mul_left (hxc w),?_⟩
  have ey' : (↑y⁻¹ : A) * (B : A) = (M : A) * (↑y⁻¹ : A) := by
    calc
      _ = (↑y⁻¹ : A) * ((B : A) * (y : A)) * (↑y⁻¹ : A) := by simp [mul_assoc]
      _ = _ := by rw [← ey, ← mul_assoc, Units.inv_mul, one_mul]
  rw [Units.val_mul, mul_assoc, ex, ← mul_assoc, ey', mul_assoc]

end
end ResearchSupport.Defs.Ramanujan
