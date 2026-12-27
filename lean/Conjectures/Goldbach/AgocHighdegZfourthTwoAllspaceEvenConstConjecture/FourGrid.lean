import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.PeriodGrid
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MetricFacts

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from WordLengths and TransferGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
namespace Qrt2.Fock
open Edge
variable {N : ℕ} [NeZero N]
def axis (N : ℕ) (i : Fin 4) : Grid N →+ ZMod N where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2] i
  map_zero' := by fin_cases i <;> rfl
  map_add' x y := by fin_cases i <;> rfl

def step (N : ℕ) [NeZero N] (i : Fin 4) : Freq N :=
  ZMod.stdAddChar.compAddMonoidHom (axis N i)

def coord3 (i : Fin 4) (x : Triple) : ℤ :=
  ![x.1,x.2.1,x.2.2.1,x.2.2.2] i

lemma coord3_le {x : Triple} {R : ℝ} :
    ‖x‖ ≤ R ↔ ∀ i : Fin 4, |(coord3 i x : ℝ)| ≤ R := by
  simp only [Prod.norm_def,max_le_iff,Int.norm_eq_abs]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  exact fun h => ⟨h 0,h 1,h 2,h 3⟩

omit [NeZero N] in
lemma axis_apply (i : Fin 4) (x : Triple) :
    axis N i (reduce N x) = (coord3 i x : ZMod N) := by
  fin_cases i <;> rfl

lemma step_eq (i : Fin 4) (x : Triple) :
    step N i (reduce N x) = Complex.exp (Complex.I *
      ((2 * Real.pi * coord3 i x / N : ℝ) : ℂ)) := by
  change ZMod.stdAddChar (axis N i (reduce N x)) = _
  rw [axis_apply,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma step_small (i : Fin 4) (x : Triple) :
    ‖step N i (reduce N x) - 1‖ ≤ 2 * Real.pi * ‖x‖ / N := by
  rw [step_eq]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    show |(N:ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (coord3_le.mp le_rfl i) (by positivity)) (Nat.cast_nonneg _)

lemma grid_balanced (x : Grid N) :
    ∃ y : Triple, reduce N y = x ∧ ‖y‖ ≤ (N:ℝ)/2 := by
  have hb (a : ZMod N) : ‖a.valMinAbs‖ ≤ (N:ℝ)/2 := by
    rw [Int.norm_eq_abs,le_div_iff₀ (by norm_num : (0:ℝ) < 2),← Int.cast_abs,Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
      (ZMod.natAbs_valMinAbs_le a)
  exact ⟨(x.1.valMinAbs,x.2.1.valMinAbs,x.2.2.1.valMinAbs,x.2.2.2.valMinAbs),
    Prod.ext (ZMod.coe_valMinAbs _) (Prod.ext (ZMod.coe_valMinAbs _) (Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _))),
    by simp only [Prod.norm_def,max_le_iff]; exact ⟨hb _,hb _,hb _,hb _⟩⟩

lemma step_large (i : Fin 4) (x : Triple) (hx : ‖x‖ ≤ (N:ℝ)/2) :
    4 * |(coord3 i x:ℝ)| / N ≤ ‖step N i (reduce N x) - 1‖ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := Real.pi_pos
  rw [step_eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |2 * Real.pi * coord3 i x / N / 2| = Real.pi * |(coord3 i x:ℝ)| / N := by
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have h : |2 * Real.pi * coord3 i x / N / 2| ≤ Real.pi / 2 := by
    rw [he,div_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left (coord3_le.mp hx i) hp.le).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [he]
  exact le_of_eq (by field_simp; ring)

end Qrt2.Fock
end
