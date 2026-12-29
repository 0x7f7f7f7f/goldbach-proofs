import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Parameter
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Pin

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
  {H : Subgroup Γ} {s : Γ} {τ : H →* H} {u : H}
  {r : H →* Mat k n} {P Q : Γ → Mat k n} {S : Mat k n}

private theorem index_cases (d : IndexData H s τ u) (g : Γ) :
    (∃ h : H, g = (h : Γ)) ∨ ∃ h : H, g = (h : Γ) * s := by
  rcases d.cover g with hg | hg
  · exact Or.inl ⟨⟨g, hg⟩, rfl⟩
  · exact Or.inr ⟨⟨g * s⁻¹, hg⟩, (inv_mul_cancel_right g s).symm⟩

private theorem index_out (d : IndexData H s τ u) (h : H) : (h : Γ) * s ∉ H :=
  fun hmem => d.out ((H.mul_mem_cancel_left h.property).mp hmem)

private theorem index_comm (d : IndexData H s τ u) (h : H) :
    s * (h : Γ) = (τ h : Γ) * s := by
  rw [d.conj, inv_mul_cancel_right]

private theorem param_left (hp : ParamAlg r P) (h : H) (g : Γ) :
    P ((h : Γ) * g) = r h * P g := by
  rw [hp.mul, hp.res h, act, ite_eq_left h.property]

theorem ParamAlg.extData (hp : ParamAlg r P) (d : IndexData H s τ u) :
    ExtData τ u r (P s) := by
  refine ⟨hp.unit s, ?_, ?_⟩
  · intro h
    rw [← param_left hp (τ h) s, ← index_comm d, hp.mul, hp.res, act, ite_eq_right d.out]
  · rw [← hp.res u, d.square, hp.mul, act, ite_eq_right d.out]

theorem exists_paramAlg (d : IndexData H s τ u) (h : ExtData τ u r S) :
    ∃ P : Γ → Mat k n, ParamAlg r P := by
  let P (g : Γ) := if hg : g ∈ H then r ⟨g, hg⟩
    else r ⟨g * s⁻¹, (d.cover g).resolve_left hg⟩ * S
  have hres (x : H) : P x = r x := by
    dsimp only [P]
    rw [dite_eq_left x.property]
  have hshift (x : H) : P ((x : Γ) * s) = r x * S := by
    dsimp only [P]
    rw [dite_eq_right (index_out d x)]
    apply congrArg (fun y : H => r y * S)
    exact Subtype.ext (mul_inv_cancel_right (x : Γ) s)
  have hleft (x : H) (g : Γ) : P ((x : Γ) * g) = r x * P g := by
    rcases index_cases d g with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← Subgroup.coe_mul, hres, hres, map_mul]
    · rw [← mul_assoc, ← Subgroup.coe_mul, hshift, hshift, map_mul, Matrix.mul_assoc]
  have hs (g : Γ) : P (s * g) = S * theta (P g) := by
    rcases index_cases d g with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [index_comm d x, hshift, hres, h.comm]
    · have heq : s * ((x : Γ) * s) = ((τ x * u : H) : Γ) := by
        rw [← mul_assoc, index_comm d x, mul_assoc, Subgroup.coe_mul, d.square]
      rw [heq, hres, map_mul, hshift, theta_mul ((Group.isUnit x).map r) h.unit,
        ← Matrix.mul_assoc, ← h.comm x, Matrix.mul_assoc, h.sq]
  refine ⟨P, ?_, hres, ?_⟩
  · intro g
    rcases index_cases d g with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hres]
      exact (Group.isUnit x).map r
    · rw [hshift]
      exact ((Group.isUnit x).map r).mul h.unit
  · intro g g'
    rcases index_cases d g with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hleft, hres, act, ite_eq_left x.property]
    · rw [mul_assoc, hleft, hs, hshift, act, ite_eq_right (index_out d x), Matrix.mul_assoc]

theorem inter_eq_isom (d : IndexData H s τ u) (hp : ParamAlg r P) (hq : ParamAlg r Q) :
    Inter H P Q = IsomSet r (form (P s)) (form (Q s)) := by
  ext x
  change (IsUnit x ∧ ∀ g, x * P g = Q g * act H g x) ↔
    IsUnit x ∧ (∀ h, x * r h = r h * x) ∧ xᵀ * form (Q s) * x = form (P s)
  refine and_congr_right fun hx => ?_
  rw [← form_equiv hx (hp.unit s) (hq.unit s)]
  constructor
  · intro hi
    constructor
    · intro h
      simpa only [hp.res h, hq.res h, act, ite_eq_left h.property] using hi h
    · simpa only [act, ite_eq_right d.out] using hi s
  · rintro ⟨hh, hs⟩ g
    rcases index_cases d g with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [hp.res, hq.res, act, ite_eq_left h.property, hh]
    · rw [param_left hp h, param_left hq h, act, ite_eq_right (index_out d h),
        ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hs, Matrix.mul_assoc]

end UPEC
