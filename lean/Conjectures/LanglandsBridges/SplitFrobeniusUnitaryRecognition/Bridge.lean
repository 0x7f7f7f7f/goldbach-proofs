import Mathlib
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Extension
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Unique

noncomputable section
open scoped Classical Matrix
open UPEC
namespace SFR

variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
  {H : Subgroup Γ} {s : Γ} {τ : H →* H} {u : H}
  {r q : H →* Mat k n} {P Q : Γ → Mat k n}

theorem restriction (H : Subgroup Γ) (P : Γ → Mat k n)
    (hu : ∀ g, IsUnit (P g)) (hm : ∀ g h, P (g * h) = P g * act H g (P h)) :
    ∃ r : H →* Mat k n, ParamAlg r P := by
  have mul (a b : H) : P (a * b : H) = P a * P b := by
    rw [Subgroup.coe_mul, hm, act, ite_eq_left a.property]
  have one : P (1 : H) = 1 := by
    apply (hu (1 : H)).mul_left_cancel
    rw [← mul, one_mul, mul_one]
  exact ⟨⟨⟨fun h => P h, one⟩, mul⟩, hu, fun _ => rfl, hm⟩

theorem conjTrace (hp : ParamAlg r P) (a b : H) :
    (P ((a : Γ) * (b : Γ) * (a : Γ)⁻¹)).trace = (P b).trace := by
  change (P (a * b * a⁻¹ : H)).trace = _
  rw [hp.res, hp.res, map_mul, map_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem secondTrace (d : IndexData H s τ u) (hp : ParamAlg r P) (h : H) :
    (P (s * (h : Γ) * s⁻¹)).trace = ((P h)⁻¹).trace := by
  rw [← d.conj, hp.res, hp.res]
  have hs := (Matrix.isUnit_iff_isUnit_det _).mp (hp.unit s)
  have hj := (Matrix.isUnit_iff_isUnit_det _).mp (pin_unit k n)
  calc
    _ = (r (τ h) * P s * (P s)⁻¹).trace := by
      rw [Matrix.mul_nonsing_inv_cancel_right _ _ hs]
    _ = _ := by
      rw [(hp.extData d).comm, Matrix.trace_mul_comm,
        Matrix.nonsing_inv_mul_cancel_left _ _ hs, theta, Matrix.trace_mul_comm,
        Matrix.nonsing_inv_mul_cancel_left _ _ hj, Matrix.trace_transpose]

theorem marked (d : IndexData H s τ u) (hp : ParamAlg r P) (hq : ParamAlg q Q)
    (h : H) (eq : (P h).charpoly = (Q h).charpoly) :
    (P h).trace = (Q h).trace ∧
    (P (s * (h : Γ) * s⁻¹)).trace = (Q (s * (h : Γ) * s⁻¹)).trace := by
  have det : (P h).det = (Q h).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff (Q h), eq]
  constructor
  · rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff (Q h), eq]
  · rw [secondTrace d hp, secondTrace d hq, Matrix.trace_eq_neg_charpoly_nextCoeff,
      Matrix.trace_eq_neg_charpoly_nextCoeff (Q h)⁻¹, Matrix.charpoly_inv _ (hp.unit h),
      Matrix.charpoly_inv _ (hq.unit h), ← Matrix.reverse_charpoly,
      ← Matrix.reverse_charpoly (Q h), det, eq]

-- Pull the form of the second parameter back along the restriction isomorphism.
private theorem pull {B x : Mat k n} (hb : Pair τ u q (eps k n) B)
    (hx : IsUnit x) (h : ∀ a, x * r a = q a * x) :
    Pair τ u r (eps k n) (xᵀ * B * x) := by
  refine ⟨((Matrix.isUnit_transpose _ |>.mpr hx).mul hb.unit).mul hx, ?_, ?_⟩
  · intro a
    have hh := congrArg Matrix.transpose (h a)
    simp only [Matrix.transpose_mul] at hh
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hh,
      Matrix.mul_assoc _ x, h, ← Matrix.mul_assoc, Matrix.mul_assoc xᵀ,
      Matrix.mul_assoc xᵀ, hb.inv]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hb.sym, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ (q u),
      ← h, ← Matrix.mul_assoc B, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem extendIso [CharZero k] [IsAlgClosed k] (d : IndexData H s τ u)
    (hp : ParamAlg r P) (hq : ParamAlg q Q)
    (hi : ∃ x : Mat k n, IsUnit x ∧ ∀ h, x * r h = q h * x) :
    ∃ x : Mat k n, IsUnit x ∧ ∀ g, x * P g = Q g * act H g x := by
  obtain ⟨x, hx, h⟩ := hi
  obtain ⟨y, hy, hc, hb⟩ := isom_of_pair d.twist (eps_sq k n)
    (hp.extData d).pair (pull (hq.extData d).pair hx h)
  have hs : x * y * P s = Q s * theta (x * y) := by
    apply (form_equiv (hx.mul hy) (hp.unit s) (hq.unit s)).mpr
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hb
  have hh (a : H) : x * y * P a = Q a * (x * y) := by
    rw [hp.res, hq.res, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  refine ⟨x * y, hx.mul hy, fun g => ?_⟩
  by_cases hg : g ∈ H
  · rw [act, ite_eq_left hg]
    exact hh ⟨g, hg⟩
  · let a : H := ⟨g * s⁻¹, (d.cover g).resolve_left hg⟩
    have ha : (a : Γ) * s = g := inv_mul_cancel_right _ _
    rw [act, ite_eq_right hg, ← ha, hp.mul, hq.mul, act, ite_eq_left a.property,
      act, ite_eq_left a.property, ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hs,
      Matrix.mul_assoc]

end SFR
