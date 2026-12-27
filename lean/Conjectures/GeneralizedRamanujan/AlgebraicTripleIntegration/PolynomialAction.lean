import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.StringCurve
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section

abbrev Coord := Fin 2 × Fin 2
abbrev Poly := MvPolynomial Coord ℂ

def entries (g : SL) (i : Coord) : ℂ := g.val i.1 i.2

def linearCoord (u : Plane) (i : Fin 2) : Poly :=
  MvPolynomial.X (i,0) * MvPolynomial.C (u 0) +
  MvPolynomial.X (i,1) * MvPolynomial.C (u 1)

theorem evalLinear (u : Plane) (i : Fin 2) (g : SL) :
    MvPolynomial.eval (entries g) (linearCoord u i) = (g • u) i := by
  change _ = Matrix.mulVec g.val u i
  simp [linearCoord,entries,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {E H F : Module.End ℂ V} {n : ℕ}

theorem algebraicFromStrings (ρ : SL →* Module.End ℂ V)
    (hs : Submodule.span ℂ (Set.range (curve (E := E) (H := H) (n := n) F)) = ⊤)
    (hc : ∀ g (x : StringPoint E H n), ρ g (curve F x) = curve F (g • x))
    (v : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ p : Poly, ∀ g, l (ρ g v) = MvPolynomial.eval (entries g) p := by
  have hv : v ∈ Submodule.span ℂ (Set.range (curve (E := E) (H := H) (n := n) F)) :=
    hs.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    refine ⟨∑ i ∈ Finset.range (x.m+1), (linearCoord x.u 0 ^ (x.m-i) * linearCoord x.u 1 ^ i) *
      MvPolynomial.C (l (dividedString F x.v i)),fun g => ?_⟩
    rw [hc]
    simp only [curve,map_sum,map_smul,smul_eq_mul,map_mul,map_pow,evalLinear,MvPolynomial.eval_C]
    rfl
  | zero => exact ⟨0,fun _ => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨p,hp⟩ := hv
    obtain ⟨q,hq⟩ := hw
    exact ⟨p+q,fun g => by rw [map_add,map_add,hp,hq,map_add]⟩
  | smul a v _ hv =>
    obtain ⟨p,hp⟩ := hv
    exact ⟨MvPolynomial.C a * p,fun g => by rw [map_smul,map_smul,smul_eq_mul,hp,map_mul,MvPolynomial.eval_C]⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
