import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.RealizationOrbit

namespace ResearchSupport.Defs.Ramanujan.Integration
open scoped Topology
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]

def Velocity (p : ℂ → A) (x : A) :=
  ∀ l : A →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (p t)) (l x) 0

namespace Velocity
variable {p q : ℂ → A} {x y : A}

theorem const (a : A) : Velocity (fun _ => a) 0 := by
  intro l
  rw [map_zero]
  exact hasDerivAt_const _ _

theorem congr (hp : Velocity p x) (h : q =ᶠ[𝓝 0] p) : Velocity q x :=
  fun l => (hp l).congr_of_eventuallyEq (h.mono fun _ he => congrArg l he)

theorem reparam (hp : Velocity p x) {f : ℂ → ℂ} {c : ℂ} (h0 : f 0 = 0)
    (hf : HasDerivAt f c 0) : Velocity (fun t => p (f t)) (c • x) := by
  intro l
  have hh := hp l
  rw [map_smul,smul_eq_mul,mul_comm]
  exact HasDerivAt.comp 0 (show HasDerivAt (fun t => l (p t)) (l x) (f 0) by rw [h0]; exact hh) hf

theorem smul (hp : Velocity p x) {f : ℂ → ℂ} {c : ℂ} (hf : HasDerivAt f c 0) :
    Velocity (fun t => f t • p t) (c • p 0 + f 0 • x) := by
  intro l
  simp only [map_add,map_smul,smul_eq_mul]
  exact hf.fun_mul (hp l)

variable [Module.Finite ℂ A]

theorem unique (hp : Velocity p x) (hq : Velocity p y) : x = y := by
  let b := Module.finBasis ℂ A
  apply b.repr.injective
  ext i
  exact (hp (b.coord i)).unique (hq (b.coord i))

theorem mul (hp : Velocity p x) (hq : Velocity q y) :
    Velocity (fun t => p t * q t) (x*q 0+p 0*y) := by
  intro l
  let b := Module.finBasis ℂ A
  let r := fun i => l.comp (LinearMap.mulLeft ℂ (b i))
  have eq (a d : A) : l (a*d) = ∑ i, b.coord i a * r i d := by
    conv => lhs; rw [← b.sum_repr a, Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,map_smul]
    rfl
  simp only [map_add,eq,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hp (b.coord i)).fun_mul (hq (r i))

end Velocity

end
end ResearchSupport.Defs.Ramanujan.Integration
