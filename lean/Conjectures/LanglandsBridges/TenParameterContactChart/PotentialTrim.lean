import Conjectures.LanglandsBridges.TenParameterContactChart.DiffWords

noncomputable section
namespace TC.Calc
open MvPolynomial

variable {R : Type} [CommRing R]

def bare : Terms := (List.finRange 8).flatMap fun i => (formal γ₀).2 (e i)

private theorem expand :
    (potential β₀ γ₀ : A R) =
      ((∑ i : Fin 8, d (i.castAdd 120) * TC.Calc.eval ((formal γ₀).1 i)) +
      TC.Calc.eval bare) +
      ∑ i : Fin 120, d (i.natAdd 8) * TC.Calc.eval ((formal γ₀).2 (-(β₀ i))) := by
  rw [potential,← read_formal,field,Finset.sum_add_distrib, bare, eval_flatMap,
    ← List.ofFn_eq_map,List.sum_ofFn]
  generalize formal γ₀ = p
  rfl

theorem base_derivative (i : Fin 120) :
    pderiv (.inl (i.natAdd 8)) (potential β₀ γ₀ : A R) =
      TC.Calc.eval ((formal γ₀).2 (-(β₀ i))) := by
  have h (j : Fin 8) : j.castAdd 120 ≠ i.natAdd 8 := by
    intro he
    have hh := congrArg Fin.val he
    change j.val = 8 + i.val at hh
    omega
  have hh (j : Fin 120) : j.natAdd 8 = i.natAdd 8 ↔ j = i := by
    constructor
    · intro he
      have hk := congrArg Fin.val he
      change 8 + j.val = 8 + i.val at hk
      exact Fin.ext (Nat.add_left_cancel hk)
    · exact fun he => congrArg (Fin.natAdd 8) he
  rw [expand]
  simp [d,field_eval,Pi.single_apply,h,hh]

theorem trim (ρ : I → A R) (hd : ∀ i, ρ (.inl i) = 0) :
    bind₁ ρ (potential β₀ γ₀) = bind₁ ρ (TC.Calc.eval bare) := by
  rw [expand]
  simp [d,hd]

theorem trim_derivative (ρ : I → A R) (hd : ∀ i, ρ (.inl i) = 0) (j : Fin 57) :
    bind₁ ρ (pderiv (.inr j) (potential β₀ γ₀)) = bind₁ ρ (TC.Calc.eval (diff j bare)) := by
  rw [expand,eval_diff]
  simp [d,hd]

theorem trim_hessian (i j : Fin 57) :
    (pderiv (.inr i) (potential β₀ γ₀ : A R)).coeff (Finsupp.single (.inr j) 1) =
      (coefficient (diff i bare) j : R) := by
  rw [← coeff_eval,eval_diff,← constant_diff,← constant_diff,expand]
  simp [d]

end TC.Calc
