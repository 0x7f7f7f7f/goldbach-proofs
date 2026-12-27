import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TransferGrid
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/-! Coefficients and the two real embeddings and complex embedding of the pure quartic order. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Quartic5.Semi
open Quartic5.Field Supply

abbrev Space := Fin 4 → ℝ
abbrev Places := Fin 3
abbrev Target := Rank.Space
abbrev Axis := Fin 4
def vals (x : Quad) (i : Axis) := Fock.coord4 i x
def coeff (x : Quad) : Space := fun i => vals x i

lemma coeff_sub (x y : Quad) : coeff (x-y) = coeff x - coeff y := by
  funext i
  fin_cases i <;> simp [coeff,vals,Fock.coord4]

lemma coeff_add (x y : Quad) : coeff (x+y) = coeff x + coeff y := by
  funext i
  fin_cases i <;> simp [coeff,vals,Fock.coord4]

lemma norm_coeff (x : Quad) : ‖coeff x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (Fock.coord4_le.mp le_rfl)
  exact Fock.coord4_le.mpr fun i => norm_le_pi_norm (coeff x) i

lemma coeff_onto (x : Axis → ℤ) : ∃ v : Quad, vals v = x := by
  refine ⟨(x 0,x 1,x 2,x 3),?_⟩
  funext i
  fin_cases i <;> rfl

def rt := Classical.choose Fejer.root_exists
theorem rt_spec : Fejer.Root rt := Classical.choose_spec Fejer.root_exists

def realAt (s : ℝ) (x : Space) := x 0 + x 1*s + x 2*((1+s^2)/2) + x 3*s*((1+s^2)/2)

def evaluation : Space →ₗ[ℝ] Target where
  toFun x := (![realAt rt x, realAt (-rt) x],
    ⟨x 0 + x 2*((1-rt^2)/2), x 1*rt + x 3*rt*((1-rt^2)/2)⟩)
  map_add' := by
    intro x y
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [realAt] <;> ring
    · apply Complex.ext <;> simp <;> ring
  map_smul' := by
    intro c x
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [realAt] <;> ring
    · apply Complex.ext <;> simp <;> ring

lemma evaluation_coeff (x : Quad) : evaluation (coeff x) = Fejer.mixed rt x := by
  rcases x with ⟨a,b,c,d⟩
  apply Prod.ext
  · rfl
  · exact Complex.ext (complexPlace_re _ _ _ _ _).symm (complexPlace_im _ _ _ _ _).symm

lemma evaluation_inj : Function.Injective evaluation := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have h0 : x 0 + x 1*rt + x 2*((1+rt^2)/2) + x 3*rt*((1+rt^2)/2) = 0 :=
    congrFun (congrArg Prod.fst hx) 0
  have h1 : x 0 + x 1*(-rt) + x 2*((1+(-rt)^2)/2) + x 3*(-rt)*((1+(-rt)^2)/2) = 0 :=
    congrFun (congrArg Prod.fst hx) 1
  have h2 : x 0 + x 2*((1-rt^2)/2) = 0 := congrArg Complex.re (congrArg Prod.snd hx)
  have h3 : x 1*rt + x 3*rt*((1-rt^2)/2) = 0 := congrArg Complex.im (congrArg Prod.snd hx)
  have ht : rt ≠ 0 := (zero_lt_one.trans rt_spec.lo).ne'
  have c : x 2 = 0 := (mul_eq_zero.mp (show x 2 * rt^2 = 0 by
    linarith only [h0,h1,h2])).resolve_right (pow_ne_zero _ ht)
  have d : x 3 = 0 := (mul_eq_zero.mp (show x 3 * rt^3 = 0 by
    linarith only [h0,h1,h3])).resolve_right (pow_ne_zero _ ht)
  have a : x 0 = 0 := by simpa [c] using h2
  have b : x 1 = 0 := (mul_eq_zero.mp (show x 1 * rt = 0 by simpa [d] using h3)).resolve_right ht
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

def evaluate : Space ≃L[ℝ] Target :=
  (LinearEquiv.ofBijective evaluation ⟨evaluation_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Space,Target,Rank.Space,Rank.RayAxis,Module.finrank_prod])).mp evaluation_inj⟩).toContinuousLinearEquiv

lemma ev_coeff (x : Quad) : evaluate (coeff x) = Fejer.mixed rt x := evaluation_coeff x

lemma ev_prod (x y : Quad) : evaluate (coeff (prod x y)) = evaluate (coeff x) * evaluate (coeff y) := by
  rw [ev_coeff,ev_coeff,ev_coeff]
  have hn : (-rt)^4=5 := by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),rt_spec.quart]
  apply Prod.ext
  · funext j
    fin_cases j
    · exact ev_mul rt_spec.quart _ _
    · exact ev_mul hn _ _
  · exact complexPlace_mul rt_spec.quart _ _

def size (x : Space) : ℝ := |(evaluate x).1 0| * |(evaluate x).1 1| * ‖(evaluate x).2‖ ^ 2

lemma mass_eq (x : Quad) : mass x = size (coeff x) := by
  rw [size,ev_coeff]
  change ((normForm x).natAbs:ℝ) = |Quartic5.ev rt x| * |Quartic5.ev (-rt) x| * ‖complexPlace rt x‖^2
  rw [Nat.cast_natAbs,Int.cast_abs,← places_prod rt_spec.quart,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖complexPlace rt x‖)]

lemma size_cont : Continuous size := by unfold size; fun_prop

lemma size_smul (a : ℝ) (x : Space) : size (a • x) = a^4 * size x := by
  simp only [size,map_smul,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,smul_eq_mul,abs_mul,mul_pow,sq_abs]
  rw [show a^4 = |a|^2 * a^2 by rw [sq_abs]; ring]
  ring

lemma evLipschitz : ∃ C : ℝ, 1 ≤ C ∧ (∀ x, ‖evaluate x‖ ≤ C * ‖x‖) ∧
    (∀ y, ‖evaluate.symm y‖ ≤ C*‖y‖) := by
  let C := max 1 (max ‖evaluate.toContinuousLinearMap‖ ‖evaluate.symm.toContinuousLinearMap‖)
  refine ⟨C,le_max_left _ _,fun x => (evaluate.toContinuousLinearMap.le_opNorm x).trans ?_,
    fun y => (evaluate.symm.toContinuousLinearMap.le_opNorm y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

end Quartic5.Semi
end
