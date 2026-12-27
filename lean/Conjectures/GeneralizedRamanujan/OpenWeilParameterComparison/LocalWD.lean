import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.OpenParameterMatch
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.CompactDifferential

/-! EDGE-Public IV C3 and II V1. Local objects in a fixed faithful complex
realization. W, its degree and the finite action of W must come from the
chosen place. J is the dual group and G its extension by the pinning action.
No openness or boundedness is built into a Weil–Deligne parameter. -/
namespace ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

structure WeilFrame (W : Type) [Group W] [TopologicalSpace W] where
  degree : W →* Multiplicative ℤ
  frob : W
  degree_frob : (degree frob).toAdd = 1
  openInertia : IsOpen (degree.ker : Set W)
  compactInertia : IsCompact (degree.ker : Set W)
  q : ℕ
  q_gt : 1 < q

def WeilFrame.half (D : WeilFrame W) : W →* ℂˣ :=
  halfNorm D.degree D.q (by exact_mod_cast D.q_gt)

structure DualFrame (W V : Type) [Group W] [TopologicalSpace W]
    [AddCommGroup V] [Module ℂ V] where
  G : Subgroup (Module.End ℂ V)ˣ
  J : Subgroup (Module.End ℂ V)ˣ
  sub : J ≤ G
  closed : RelativelyClosed J
  normal : ∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J
  Delta : Type
  [groupDelta : Group Delta]
  [finiteDelta : Finite Delta]
  proj : G →* Delta
  kernel : ∀ g : G, proj g = 1 ↔ g.val ∈ J
  action : W →* Delta
  locallyConstant : IsOpen (action.ker : Set W)

structure LocalWD (D : WeilFrame W) (B : DualFrame W V) where
  r : W →* B.G
  overAction : ∀ w, B.proj (r w) = B.action w
  inertiaFinite : Finite (inertiaImage r D.degree.ker)
  inertiaSmooth : IsOpen ((r.comp D.degree.ker.subtype).ker : Set D.degree.ker)
  frobeniusSemisimple : Module.End.IsSemisimple (r D.frob).val.val
  N : Module.End ℂ V
  tangent : Tangent B.J N
  nilpotent : IsNilpotent N
  covariance : ∀ w, conjMap (r w).val N = (D.half w : ℂ)^2 • N

variable {D : WeilFrame W} {B : DualFrame W V}

/-- One dual group conjugator must work on every Weil value and on monodromy. -/
def Matches (P Q : LocalWD D B) : Prop :=
  ∃ g : B.G, g.val ∈ B.J ∧ (∀ w, g * P.r w * g⁻¹ = Q.r w) ∧ conjMap g.val P.N = Q.N

def Completes (P : LocalWD D B) (φ : W × SL →* B.G) : Prop :=
  RealizesWD P.r D.half P.N φ ∧ (∀ s, (φ (1,s)).val ∈ B.J) ∧
  ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ s,
    l ((φ (1,s)).val.val v) = MvPolynomial.eval (entries s) p

/-- Boundedness in a faithful realization, on both matrices and inverses
since the Weil factor is a group. No boundedness is imposed on SL₂. -/
def BoundedWeil (φ : W × SL →* B.G) : Prop :=
  ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ c : ℝ, ∀ w : W, ‖l ((φ (w,1)).val.val v)‖ ≤ c

def PureZero (P : LocalWD D B) : Prop :=
  ∃ φ : W × SL →* B.G, Completes P φ ∧ BoundedWeil (B := B) φ

theorem matchesGenerators (P Q : LocalWD D B) :
    Matches P Q ↔ ∃ g : B.G, g.val ∈ B.J ∧
      g * P.r D.frob * g⁻¹ = Q.r D.frob ∧
      (∀ a : D.degree.ker, g * P.r a.val * g⁻¹ = Q.r a.val) ∧ conjMap g.val P.N = Q.N := by
  constructor
  · rintro ⟨g,hg,h,hN⟩
    exact ⟨g,hg,h _,fun a => h _,hN⟩
  rintro ⟨g,hg,hf,hi,hN⟩
  refine ⟨g,hg,fun w => ?_,hN⟩
  let S := ((MulAut.conj g).toMonoidHom.comp P.r).eqLocus Q.r
  have hs : Subgroup.closure (insert D.frob (D.degree.ker : Set W)) ≤ S := by
    rw [Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact hf
    · exact hi ⟨a,ha⟩
  rw [inertiaGenerates _ _ D.degree_frob] at hs
  exact hs (Subgroup.mem_top w)

theorem matchesCompletions (P Q : LocalWD D B) (m : Matches P Q)
    (φ ψ : W × SL →* B.G) (hp : Completes P φ) (hq : Completes Q ψ) :
    ∃ g : B.G, g.val ∈ B.J ∧ (∀ w, g * P.r w * g⁻¹ = Q.r w) ∧
      conjMap g.val P.N = Q.N ∧ ∀ x, g * φ x * g⁻¹ = ψ x := by
  obtain ⟨g,hg,hr,hN⟩ := m
  exact wdConjugate B.J B.sub B.closed B.normal Q.r P.r D.half Q.N P.N Q.tangent
    ψ φ hq.1 hp.1 g hg hr hN

end
end ResearchSupport.Defs.Ramanujan.C3
