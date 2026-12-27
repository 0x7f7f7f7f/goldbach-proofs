import Mathlib
import Conjectures.GeneralizedRamanujan.JointScalarRead

/-! EDGE-Public II, Appendix A.1, and IV C3.
Regular functions in a fixed faithful embedding use entries of both a
matrix and its inverse. Each word tests the whole tuple simultaneously.
The Weil/Galois source and the actual excursion operators enter separately. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]

abbrev TuplePolynomial (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) :=
  MvPolynomial (Fin n × Bool × (A →ₗ[ℂ] ℂ)) ℂ

def tupleEval {n : ℕ} (p : TuplePolynomial A n) (x : Fin n → Aˣ) : ℂ :=
  MvPolynomial.eval (fun b => b.2.2 (if b.2.1 then (x b.1).val else ((x b.1)⁻¹).val)) p

structure ExcursionWord (Γ : Type) (G J : Subgroup Aˣ) where
  arity : ℕ
  legs : Fin arity → Γ
  test : TuplePolynomial A arity
  invariant : ∀ a ∈ J, ∀ b ∈ J, ∀ x : Fin arity → Aˣ,
    (∀ i, x i ∈ G) → tupleEval test (fun i => a * x i * b) = tupleEval test x

variable {Γ : Type} [Group Γ] {G J : Subgroup Aˣ}

def jointValue (σ : Γ →* G) (i : ExcursionWord Γ G J) : ℂ :=
  tupleEval i.test (fun k => (σ (i.legs k)).val)

theorem jointValue_conj (σ τ : Γ →* G) (g : G) (hg : g.val ∈ J)
    (h : ∀ a, g*σ a*g⁻¹ = τ a) :
    jointValue (J := J) σ = jointValue τ := by
  funext i
  unfold jointValue
  simp_rw [← h]
  exact (i.invariant _ hg _ (J.inv_mem hg) _ (fun k => (σ (i.legs k)).property)).symm

variable {U : Type} [AddCommGroup U] [Module ℂ U] {I : Type}

def JointVector (T : I → Module.End ℂ U) (chi : I → ℂ) (x : U) : Prop :=
  ∀ i, ∃ k : ℕ, ((T i - chi i • 1)^k) x = 0

/-- A genuine spectral projection acts as the identity on the required
generalized eigenspace and kills all other generalized eigenspaces. -/
def JointProjection (T : I → Module.End ℂ U) (chi : I → ℂ) (P : Module.End ℂ U) : Prop :=
  (∀ x, JointVector T chi (P x)) ∧ (∀ x, JointVector T chi x → P x = x) ∧
  ∀ μ : I → ℂ, μ ≠ chi → ∀ x, JointVector T μ x → P x = 0

def SpannedByJoint (T : I → Module.End ℂ U) : Prop :=
  Submodule.span ℂ {x | ∃ μ, JointVector T μ x} = ⊤

theorem projectionUnique {T : I → Module.End ℂ U} {μ : I → ℂ}
    {P Q : Module.End ℂ U} (hs : SpannedByJoint T)
    (hp : JointProjection T μ P) (hq : JointProjection T μ Q) : P = Q := by
  ext x
  have hx : x ∈ Submodule.span ℂ {x | ∃ ν, JointVector T ν x} :=
    hs.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U))
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ν,hν⟩ := hv
    by_cases h : ν = μ
    · subst ν; rw [hp.2.1 _ hν,hq.2.1 _ hν]
    · rw [hp.2.2 _ h _ hν,hq.2.2 _ h _ hν]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

/-- At fixed level U is the full direct sum. The map j is extension by
zero from the neutral component. No stability of that component under T
is assumed. -/
def OccursOnFullSum {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : ExcursionWord Γ G J → Module.End ℂ U) (j : M →ₗ[ℂ] U) (σ : Γ →* G) : Prop :=
  SpannedByJoint T ∧ Function.Injective j ∧
    ∃ P : Module.End ℂ U, JointProjection T (jointValue σ) P ∧ ∃ x, P (j x) ≠ 0

theorem readAtOccurrence {M : Type} [AddCommGroup M] [Module ℂ M]
    {T : ExcursionWord Γ G J → Module.End ℂ U} {j : M →ₗ[ℂ] U} {σ : Γ →* G}
    (ho : OccursOnFullSum T j σ) (i : ExcursionWord Γ G J) (c : ℂ)
    (hc : ∀ P : Module.End ℂ U, JointProjection T (jointValue σ) P →
      ∀ x, T i (P (j x)) = c • P (j x)) : c = jointValue σ i := by
  obtain ⟨_,_,P,hP,x,hx⟩ := ho
  obtain ⟨k,hk⟩ := hP.1 (j x) i
  exact Conjectures.GeneralizedRamanujan.JointScalarRead U (T i) _ c _ k hx (hc P hP x) hk

end
end ResearchSupport.Defs.Ramanujan.C3
