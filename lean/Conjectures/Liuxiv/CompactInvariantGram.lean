import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

private theorem gramMulInv {G : Type} [Group G] (x y : G) : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by
  rw [mul_inv_rev,inv_inv]

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate

private theorem gramEntry {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [Fintype I] (F : X → Matrix I I ℂ) (h : Continuous F) (a b : I → ℂ) :
    (∑ i, a i * ∑ j, (∫ g, F g i j ∂μ) * b j) =
      ∫ g, ∑ i, a i * ∑ j, F g i j * b j ∂μ := by
  have h1 (i j) : Continuous (fun g => F g i j * b j) := (h.matrix_elem i j).mul continuous_const
  have h2 (i) : Continuous (fun g => a i * ∑ j, F g i j * b j) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => h1 i j)
  rw [integral_finsetSum _ (fun i _ => (h2 i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_finsetSum _ (fun j _ =>
    (h1 i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_mul_const]

private theorem gramPositive {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (μ : Measure X)
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] (f : X → ℂ)
    (h : Continuous f) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  have hi : Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x⟩ := ‹Nonempty X›
  apply Complex.pos_iff.mpr
  constructor
  · change 0 < RCLike.re (∫ x, f x ∂μ)
    rw [← integral_re hi]
    exact integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp h)
      hi.re (fun y => (Complex.pos_iff.mp (hp y)).1.le) (Complex.pos_iff.mp (hp x)).1.ne'
  · change 0 = RCLike.im (∫ x, f x ∂μ)
    rw [← integral_im hi]
    have hz (y) : RCLike.im (f y) = 0 := (Complex.pos_iff.mp (hp y)).2.symm
    simp [hz]

theorem Conjectures.Liuxiv.CompactInvariantGram : (∀ (I : Type) [Fintype I] [DecidableEq I]
  (H : Subgroup (Matrix.GeneralLinearGroup I ℂ)),
  IsCompact (H : Set (Matrix.GeneralLinearGroup I ℂ)) →
  letI : PartialOrder ℂ := Complex.partialOrder
  ∃ P : Matrix I I ℂ, P.PosDef ∧
    ∀ g ∈ H, g.val.conjTranspose * P * g.val = P) := by
  intro I _ _ H hc
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haar
  let U := fun g : H => (g⁻¹).val.val
  have hu : Continuous U := Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)
  let F := fun g : H => (U g)ᴴ * U g
  have hf : Continuous F := hu.matrix_conjTranspose.matrix_mul hu
  have hp (g) : (F g).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self (U g) (mulVec_injective_iff_isUnit.mpr (g⁻¹).val.isUnit)
  let P : Matrix I I ℂ := Matrix.of fun i j => ∫ g, F g i j ∂μ
  refine ⟨P,Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_,?_⟩
  · ext i j
    change conj (∫ g, F g j i ∂μ) = ∫ g, F g i j ∂μ
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => congrArg (fun M => M i j) (hp g).isHermitian
  · intro x hx
    change (∑ i, star x i * ∑ j, (∫ g, F g i j ∂μ) * x j) > 0
    rw [gramEntry μ F hf (star x) x]
    apply gramPositive
    · exact continuous_const.dotProduct (hf.matrix_mulVec continuous_const)
    · exact fun g => (hp g).dotProduct_mulVec_pos hx
  · intro g hg
    let a : H := ⟨g,hg⟩
    have he (b : H) : F (a⁻¹*b) = g.valᴴ * F b * g.val := by
      have hv : U (a⁻¹*b) = U b * g.val := by
        unfold U
        rw [gramMulInv]
        rfl
      unfold F
      rw [hv,conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Matrix.mul_apply]
    change (∑ t, g.valᴴ i t * ∑ l, (∫ b, F b t l ∂μ) * g.val l j) = ∫ b, F b i j ∂μ
    rw [gramEntry μ F hf (fun t => g.valᴴ i t) (fun l => g.val l j)]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) (fun b => F b i j) a⁻¹)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro b
    dsimp only
    rw [he,Matrix.mul_assoc]
    rfl
