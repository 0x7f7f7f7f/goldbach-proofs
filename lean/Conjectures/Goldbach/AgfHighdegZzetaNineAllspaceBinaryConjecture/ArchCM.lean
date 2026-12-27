import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.FormsCM

/-! Real coordinates for the ninth cyclotomic algebra. The concrete lattice
coordinates used in this proof differ from the basis chosen by mathlib.
We identify them by their values on integral vectors. -/
noncomputable section
open Finset NumberField CMGold
open scoped Classical BigOperators
namespace NineCM.Semi
open NineCM.Field Supply
open Band (Axis vals axisVec vals_expand vals_le)

abbrev Space := Fin 6 → ℝ
abbrev Places := InfinitePlace K
abbrev Target := Arch K

def coeff (x : Triple) : Space := fun i => vals x i

lemma coeff_sub (x y : Triple) : coeff (x-y) = coeff x - coeff y := by
  funext i
  fin_cases i <;> simp [coeff,vals]

lemma coeff_add (x y : Triple) : coeff (x+y) = coeff x + coeff y := by
  funext i
  fin_cases i <;> simp [coeff,vals]

lemma norm_coeff (x : Triple) : ‖coeff x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => vals_le le_rfl i
  have h (i : Axis) : |(vals x i : ℝ)| ≤ ‖coeff x‖ := norm_le_pi_norm (coeff x) i
  rw [Prod.norm_def,max_le_iff,Cubic81.Supply.height_iff,Cubic81.Supply.height_iff]
  exact ⟨⟨h 0,h 1,h 2⟩,h 3,h 4,h 5⟩

lemma coeff_onto (x : Axis → ℤ) : ∃ v : Triple, vals v = x := by
  refine ⟨((x 0,x 1,x 2),(x 3,x 4,x 5)),?_⟩
  funext i
  fin_cases i <;> rfl

def evaluation : Space →ₗ[ℝ] Target where
  toFun x := ∑ i, x i • CMGold.emb (ofTriple (axisVec i))
  map_add' := by intro x y; simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by intro a x; simp only [Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul,RingHom.id_apply]

lemma evaluation_coeff (x : Triple) :
    evaluation (coeff x) = CMGold.emb (ofTriple x) := by
  let f : Triple →+ Target :=
    { toFun := fun y => CMGold.emb (ofTriple y)
      map_zero' := by simp
      map_add' := by intro u v; rw [map_add,CMGold.emb_add] }
  have h := congrArg f (vals_expand x)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  change (∑ i, ((vals x i : ℤ) : ℝ) • f (axisVec i)) = f x
  simpa only [Int.cast_smul_eq_zsmul] using h

lemma evaluation_onto : Function.Surjective evaluation := by
  intro w
  let b := RingOfIntegers.basis K
  let z := archInv K w
  choose y hy using fun i => ofTriple_onto (b i)
  refine ⟨∑ i, z i • coeff (y i),?_⟩
  apply (archInv K).injective
  simp only [map_sum,map_smul,evaluation_coeff,hy,archInv_emb]
  funext j
  simp [Finset.sum_apply,coord,b,Module.Basis.repr_self,z,Finsupp.single_apply]

lemma evaluation_bij : Function.Bijective evaluation := by
  have he : Module.finrank ℝ Space = Module.finrank ℝ Target := by
    rw [← (archFw K).toLinearEquiv.finrank_eq,Module.finrank_pi,Module.finrank_pi,
      show Fintype.card (Idx K) = 6 by change deg K = 6; rw [deg_eq,rank]]
    rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr evaluation_onto,
    evaluation_onto⟩

def ev : Space ≃L[ℝ] Target :=
  (LinearEquiv.ofBijective evaluation evaluation_bij).toContinuousLinearEquiv

lemma ev_coeff (x : Triple) : ev (coeff x) = CMGold.emb (ofTriple x) :=
  evaluation_coeff x

lemma ev_prod (x y : Triple) : ev (coeff (prod x y)) = ev (coeff x) * ev (coeff y) := by
  rw [ev_coeff,ev_coeff,ev_coeff,ofTriple_mul,CMGold.emb_mul]

def size (x : Space) : ℝ := ∏ i, ‖ev x i‖ ^ 2

lemma mass_eq (x : Triple) : mass x = size (coeff x) := by
  rw [size,ev_coeff,prod_norm_emb_sq,nrm_eq]
  rfl

lemma size_cont : Continuous size := by unfold size; fun_prop

lemma size_smul (a : ℝ) (x : Space) : size (a • x) = a^6 * size x := by
  simp only [size,map_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    prod_mul_distrib,prod_const,card_univ,placeCount]
  ring

lemma evLipschitz : ∃ C : ℝ, 1 ≤ C ∧ (∀ x, ‖ev x‖ ≤ C * ‖x‖) ∧
    (∀ y, ‖ev.symm y‖ ≤ C*‖y‖) := by
  let C := max 1 (max ‖ev.toContinuousLinearMap‖ ‖ev.symm.toContinuousLinearMap‖)
  refine ⟨C,le_max_left _ _,fun x => (ev.toContinuousLinearMap.le_opNorm x).trans ?_,
    fun y => (ev.symm.toContinuousLinearMap.le_opNorm y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

end NineCM.Semi
end
