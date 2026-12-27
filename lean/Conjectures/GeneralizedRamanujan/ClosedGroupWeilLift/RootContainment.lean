import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.CorrectedParameter
import Conjectures.GeneralizedRamanujan.TangentRootContainment
import Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev MatrixTest (V : Type) [AddCommGroup V] [Module ℂ V] :=
  MvPolynomial (Module.End ℂ V →ₗ[ℂ] ℂ) ℂ

def test (p : MatrixTest V) (x : Module.End ℂ V) :=
  MvPolynomial.eval (fun l : Module.End ℂ V →ₗ[ℂ] ℂ => l x) p

def Vanishes (G : Subgroup (Module.End ℂ V)ˣ) (p : MatrixTest V) :=
  ∀ u ∈ G, test p u.val = 0

def RelativelyClosed (G : Subgroup (Module.End ℂ V)ˣ) :=
  ∀ u : (Module.End ℂ V)ˣ, (∀ p : MatrixTest V, Vanishes G p → test p u.val = 0) → u ∈ G

def Tangent (G : Subgroup (Module.End ℂ V)ˣ) (D : Module.End ℂ V) :=
  ∀ p : MatrixTest V, Vanishes G p → HasDerivAt (fun t : ℂ => test p (1 + t • D)) 0 0

theorem rootLands (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (ρ : SL →* Module.End ℂ V) (n : ℕ) (hn : 2 ≤ n)
    (D : Module.End ℂ V) (hd : Tangent G D)
    (r : ℂ → SL) (hr : ∀ s t, r (s+t) = r s * r t)
    (he : ∀ t, ρ (r t) = truncated n D t) (t : ℂ) :
    ρ.toHomUnits (r t) ∈ G := by
  let U := {x : Module.End ℂ V | ∃ u ∈ G, u.val = x}
  have ho : 1 ∈ U := ⟨1,G.one_mem,rfl⟩
  have hm : ∀ a ∈ U, ∀ b ∈ U, a*b ∈ U := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨u*v,G.mul_mem hu hv,rfl⟩
  have h0 : r 0 = 1 := by
    have h := hr 0 0
    rw [zero_add] at h
    exact (mul_left_cancel (show r 0 * r 0 = r 0 * 1 by rw [← h,mul_one]))
  have hpoly := Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates (Module.End ℂ V) D n hn
  apply hc
  intro p hp
  change test p (ρ (r t)) = 0
  rw [he]
  refine Conjectures.GeneralizedRamanujan.TangentRootContainment (Module.End ℂ V) D
    (truncated n D) (by rw [← he,h0,map_one]) (fun l => (hpoly l).2)
    (fun s t => by rw [← he,← he,← he,hr,map_mul]) (fun l => (hpoly l).1)
    U ho hm (fun q hq => hd q (fun u hu => hq _ ⟨u,hu,rfl⟩)) p ?_ t
  rintro _ ⟨u,hu,rfl⟩
  exact hp u hu

theorem lands (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (ρ : SL →* Module.End ℂ V) (n : ℕ) (hn : 2 ≤ n)
    (E F : Module.End ℂ V) (he : Tangent G E) (hf : Tangent G F)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t) (s : SL) :
    ρ.toHomUnits s ∈ G := by
  have hs : s ∈ Submonoid.closure (Set.range roots) := by rw [generate]; trivial
  induction hs using Submonoid.closure_induction with
  | one => exact (map_one ρ.toHomUnits).symm ▸ G.one_mem
  | mul g h _ _ hg hh => rw [map_mul]; exact G.mul_mem hg hh
  | mem g hg =>
    obtain ⟨⟨b,t⟩,rfl⟩ := hg
    cases b
    · exact rootLands G hc ρ n hn F hf lower (Matrix.SpecialLinearGroup.transvection_add one_ne_zero) hl t
    · exact rootLands G hc ρ n hn E he upper (Matrix.SpecialLinearGroup.transvection_add zero_ne_one) hu t

end
end ResearchSupport.Defs.Ramanujan.Integration
