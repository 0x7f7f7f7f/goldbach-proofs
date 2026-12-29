import Conjectures.LanglandsBridges.TenParameterContactChart.DerivedTerms
import Conjectures.LanglandsBridges.TenParameterContactChart.CriticalEval

/-! The critical section over the zero field stratum has just 21 nonzero
    coordinates. The substitution is valid integrally. -/

noncomputable section
namespace TC.Calc
open MvPolynomial (bind₁ pderiv X C)

def W : Fin 57 → PairMon := ![(1,1,0), (1,0,1), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (-1,1,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (-1,0,1), (-1,0,1), (0,0,0),
  (0,0,0), (0,0,0), (-1,2,0), (1,2,0), (1,2,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (-2,1,1), (-1,1,1), (1,1,1), (0,0,0), (0,0,0),
  (0,0,0), (1,3,0), (2,3,0), (2,3,0), (0,0,0), (0,0,0),
  (0,0,0), (1,0,2), (-1,0,2), (0,0,0), (0,0,0), (1,2,1),
  (3,2,1), (0,0,0), (0,0,0), (2,4,0), (0,0,0), (1,1,2),
  (0,0,0), (1,3,1), (0,0,0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem stationary (i : Fin 55) :
    norm ((D₀ i).map (convert W)) = [] := by
  revert i
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem value : norm (H₀.map (convert W)) = [(1,0,3),(-1,5,0)] := by
  decide +kernel

private def signs : Fin 10 → ℤ := ![1,1,-1,1,-1,1,-1,-1,-1,-1]

set_option maxRecDepth 24000 in
private theorem marked_value (i : Fin 10) :
    norm ((marked i).map (convert W)) = [(signs i,a i,b i)] := by
  revert i
  decide +kernel

private theorem sign_ok (i : Fin 10) : signs i = 1 ∨ signs i = -1 := by
  revert i
  decide +kernel

theorem section_exists (R : Type) [CommRing R] :
    ∃ ρ : I → A R, (∀ i, ρ (.inl i) = 0) ∧
      ρ (.inr 0) = X (.inr 0) ∧ ρ (.inr 1) = X (.inr 1) ∧
      (∀ j, bind₁ ρ (pderiv (tail j) (potential β₀ γ₀)) = 0) ∧
      bind₁ ρ (potential β₀ γ₀) = -(X (.inr 0))^5 + X (.inr 1)^3 ∧
      ∀ j : Fin 10, ∃ u : R, IsUnit u ∧
        bind₁ ρ (pderiv (.inl (c₀ j)) (potential β₀ γ₀)) =
          C u * X (.inr 0)^a j * X (.inr 1)^b j := by
  have hd : ∀ i, sec (R := R) W (.inl i) = 0 := fun _ => rfl
  refine ⟨sec W, hd, ?_, ?_, ?_, ?_, ?_⟩
  · change (val (1,1,0) : A R) = X xi
    simp [val]
  · change (val (1,0,1) : A R) = X yi
    simp [val]
  · intro j
    rw [tail,trim_derivative _ hd,bare_eq,diff_eq,section_eval,stationary,total_nil]
  · rw [trim _ hd,bare_eq,section_eval,value]
    simp [val,xi,yi]
    ring
  · intro j
    refine ⟨(signs j : R), ?_, ?_⟩
    · rcases sign_ok j with h|h <;> simp [h]
    · rw [c₀_eq,base_derivative,marked_eq,section_eval,marked_value,total_cons,total_nil,add_zero]
      rfl

end TC.Calc
