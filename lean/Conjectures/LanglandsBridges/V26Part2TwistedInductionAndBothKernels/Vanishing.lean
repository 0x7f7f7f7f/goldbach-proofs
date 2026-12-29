import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Parameters
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Cover
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Descend
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Opposite

/-! A common quotient for opposite signs induces a common quotient of
split principal series after twisted coinvariants. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)


def other (z' : ℂ) (hz' : z' ≠ 0) : Setup k G n :=
  { D with
    z₀ := z'
    zne := hz'
    s := -D.s
    sign := by
      rcases D.sign with h|h <;> simp [h] }

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : G →* Module.End ℂ V)

def Surj (W : Submodule ℂ (G → ℂ)) (p : (G → ℂ) →ₗ[ℂ] V) : Prop :=
  W ≤ D.S ∧
  (∀ v ∈ W, ∀ a : G, Avg.right G a v ∈ W ∧ p (Avg.right G a v) = ρ a (p v)) ∧
  ∀ w : V, ∃ v ∈ W, p v = w

abbrev relations := Avg.Rall ρ (U D.g) D.xi

theorem stable : ∀ h : ↥D.H, ∀ v ∈ D.relations ρ, ρ h v ∈ D.relations ρ :=
  fun h => D.H_stable ρ h h.property

abbrev quotientAct := Avg.descend D.H (U D.g) D.xi ρ (D.stable ρ)

variable [LocallyCompactSpace k] {D ρ}
  {F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ)}
  {W W' : Submodule ℂ (G → ℂ)} {p p' : (G → ℂ) →ₗ[ℂ] V}

theorem presentation (hf : D.Good F) (hw : D.Surj ρ W p)
    {x} (hx : D.Line x) {gH} (hg : D.Aligned x gH) :
    ∃ f, LiuSplit.Presents gH D.q D.ord D.parameters (D.quotientAct ρ) (W.map F) f :=
  Avg.presents D.H (U D.g) D.xi ρ (D.stable ρ) gH D.q D.ord D.parameters D.S F W p
    D.xi_one D.xi_mul D.cover (fun v h => (hf v h).2.1) (fun v h => (hf v h).2.2)
    hw.1 hw.2.1 hw.2.2 (fun v h => hx.induced hg (hf v h).1)

theorem vanish (hf : D.Good F) (hw : D.Surj ρ W p) (hs : D.hasLine)
    (z' : ℂ) (hz' : z' ≠ 0) (hw' : (D.other z' hz').Surj ρ W' p') :
    D.relations ρ = ⊤ := by
  obtain ⟨x,hx,hker,hne,hq⟩ := hs
  have hx' : D.Line x := ⟨hx,hker,hne,hq⟩
  obtain ⟨gH,hm,hg⟩ := hx'.aligned
  obtain ⟨f,hf'⟩ := presentation hf hw hx' hg
  let D' := D.other z' hz'
  have hy : D'.Line x := ⟨hx,hker,hne,hq⟩
  have hg' : D'.Aligned x gH := hg
  obtain ⟨F',hF',_⟩ := D'.full_transform
  obtain ⟨j,hj⟩ := presentation hF' hw' hy hg'
  apply Avg.top_of_trivial
  apply LiuSplit.opposite D.sc hm D.parameters_ne D'.parameters_ne hf' hj D.hn _ D.s D.sign
    D.parameters_end D'.parameters_end
  intro i
  exact (D.parameters_early i).trans (D'.parameters_early i).symm

end Setup
end TJ
