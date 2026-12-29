import Conjectures.LanglandsBridges.HighestRootCommonFibres.Model
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Skew

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC
open ERL (F inc tau Intg intg_one intg_zero intg_sum intg_intCast tau_ne)

abbrev X (n : ℕ) (k : Type) [Field k] := Fin n → F k
variable {n : ℕ} {k : Type} [Field k]

def ok (w : X n k) : Prop := ∀ j, Intg (w j)

def unitV (k : Type) [Field k] (i : Fin n) : X n k :=
  fun j => if i = j then 1 else 0

theorem unit_ok (k : Type) [Field k] (i : Fin n) : ok (unitV k i) := by
  intro j
  unfold unitV
  split
  · exact intg_one
  · exact intg_zero

def pair (y w : X n k) : F k := ∑ j, y j * w j

theorem pair_ok {y w : X n k} (hy : ok y) (hw : ok w) : Intg (pair y w) :=
  intg_sum _ fun j _ => (hy j).mul (hw j)

theorem pair_unit (y : X n k) (i : Fin n) : pair y (unitV k i) = y i := by
  simp [pair,unitV,mul_ite]

theorem intg_sign_iff (a b : L) (w : F k) :
    Intg (sign (F k) a b * w) ↔ Intg w := by
  have h : Intg (sign (F k) a b) := by
    unfold sign
    split
    · exact intg_one
    · exact intg_one.neg
  refine ⟨fun hh => ?_,h.mul⟩
  simpa only [← mul_assoc,sign_sq,one_mul] using h.mul hh

theorem row_point (a b : Fin n) (z : ERL.O k) (w : X n k) (j : Fin n) :
    row w (a,b,z) j = w j + if j = a then inc k z * w b else 0 := by
  by_cases h : j = a <;> simp [row,h]

theorem row_surj (a b : Fin n) (z : ERL.O k) (hab : a ≠ b) :
    Function.Surjective (fun w => row w (a,b,z)) := by
  intro w
  refine ⟨row w (a,b,-z),?_⟩
  funext j
  change row (row w (a,b,-z)) (a,b,z) j = _
  rw [row_point,row_point,row_point,ite_eq_right (Ne.symm hab),add_zero,map_neg]
  split <;> ring

theorem row_hom (a b : Fin n) (z : ERL.O k) (c : F k) (w : X n k) :
    row (c • w) (a,b,z) = c • row w (a,b,z) := by
  funext j
  simp only [row_point,Pi.smul_apply,smul_eq_mul]
  split <;> ring

def diag (w : X n k) : X n k := fun j =>
  (if j.val = 0 then (tau k)⁻¹ else (1 : F k)) * w j

theorem diag_surj : Function.Surjective (diag (n := n) (k := k)) := by
  intro w
  refine ⟨fun j => (if j.val = 0 then tau k else 1) * w j,?_⟩
  funext j
  simp only [diag]
  split
  · rw [inv_mul_cancel_left₀ (tau_ne k)]
  · simp

theorem diag_hom (c : F k) (w : X n k) : diag (c • w) = c • diag w := by
  funext j
  simp only [diag,Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_row {a b : Fin n} (hab : a ≠ b) (z : ERL.O k) (y w : X n k) :
    pair (fun j => y j - if j = b then inc k z * y a else 0) (row w (a,b,z)) = pair y w := by
  have h (j : Fin n) :
      (y j - if j = b then inc k z * y a else 0) * row w (a,b,z) j =
      y j * w j + (if j = a then inc k z * y a * w b else 0) -
        (if j = b then inc k z * y a * w b else 0) := by
    rw [row_point]
    by_cases h : j = a
    · subst j
      simp only [hab,ite_false,ite_true]
      ring
    by_cases h' : j = b
    · subst j
      simp only [h,ite_false,ite_true]
      ring
    simp [h,h']
  simp [pair,h,Finset.sum_add_distrib,Finset.sum_sub_distrib]

end HRC.Fund
