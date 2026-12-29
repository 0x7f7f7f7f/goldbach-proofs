import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Lie.Free
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.PiLex
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Instances.Matrix

/-!
# Invariant tensors in the free Lie algebra

The argument uses the span of right-nested brackets in each degree. Inclusion in
the Lie submodule of the statement suffices for the lower bound.

* Haar averaging compares fixed dimensions via the characters of the two actions.
* The factorial determinant counts a family of independent column alternants.
* A graded splitting of words gives the Witt character identity by cyclicity of trace.
* Coefficient transport and rational rotations transfer the lower bound to the
  algebraically closed field of the statement.
-/

noncomputable section

open MeasureTheory Matrix
namespace Rectangle

abbrev SU (b : ℕ) := Matrix.specialUnitaryGroup (Fin b) ℂ

variable {b : ℕ}

theorem entry_bound (g : SU b) (i j : Fin b) : ‖g.val i j‖ ≤ 1 := by
  have hj := congrArg (fun A : Matrix (Fin b) (Fin b) ℂ => (A j j).re)
    (Matrix.mem_unitaryGroup_iff'.mp g.property.1)
  have hsum : ∑ k, ‖g.val k j‖ ^ 2 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum,
      Complex.sq_norm, Complex.normSq_apply, Complex.mul_re] using hj
  have hi : ‖g.val i j‖ ^ 2 ≤ 1 := hsum ▸
    Finset.single_le_sum (f := fun k => ‖g.val k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

local instance : IsTopologicalGroup (SU b) where
  continuous_inv := show Continuous (fun g : SU b => (g⁻¹ : SU b)) from
    (continuous_subtype_val.star).subtype_mk _

local instance : CompactSpace (SU b) := by
  let M := Matrix (Fin b) (Fin b) ℂ
  have hc : IsClosed (SU b : Set M) := by
    have he : (SU b : Set M) =
        {g : M | star g * g = 1} ∩ {g : M | g.det = 1} := by
      ext g
      exact Matrix.mem_specialUnitaryGroup_iff.trans
        (and_congr_left' Matrix.mem_unitaryGroup_iff')
    rw [he]
    exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hc
  intro g hg i j
  simpa [Metric.mem_closedBall] using entry_bound ⟨g, hg⟩ i j

local instance : MeasurableSpace (SU b) := borel _
local instance : BorelSpace (SU b) := ⟨rfl⟩

def haar (b : ℕ) : Measure (SU b) := Measure.haarMeasure ⊤

local instance : IsProbabilityMeasure (haar b) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

local instance : (haar b).IsMulLeftInvariant := by unfold haar; infer_instance

section Average

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  (ρ : SU b →* (U →L[ℂ] U))

def invariants : Submodule ℂ U where
  carrier := {x | ∀ g, ρ g x = x}; add_mem' := by intro x y hx hy g; rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero _
  smul_mem' := by intro c x hx g; rw [map_smul, hx g]

def character (g : SU b) := LinearMap.trace ℂ U (ρ g).toLinearMap

/-- Haar averaging factors through the fixed subspace, with the inclusion as a section. -/
theorem average_character (hc : Continuous ρ) :
    (∫ g, character ρ g ∂haar b) = (Module.finrank ℂ (invariants ρ) : ℂ) := by
  let : NormedSpace ℝ U := NormedSpace.restrictScalars ℝ ℂ U
  let : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let : FiniteDimensional ℂ (U →L[ℂ] U) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have hi : Integrable ρ (haar b) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P := ∫ g, ρ g ∂haar b
  have hP (g : SU b) : ρ g * P = P := by
    let L := ContinuousLinearMap.compL ℂ U U U (ρ g)
    change L (∫ x, ρ x ∂haar b) = _
    rw [← L.integral_comp_comm hi]
    have he : (fun x => L (ρ x)) = fun x => ρ (g * x) := by
      funext x
      rw [map_mul]
      rfl
    have hm : AEStronglyMeasurable ρ (Measure.map (g * ·) (haar b)) := by
      rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self]
      exact hi.aestronglyMeasurable
    rw [he, ← integral_map (φ := fun x => g * x) (continuous_const.mul continuous_id).aemeasurable hm,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  let π : U →ₗ[ℂ] invariants ρ := P.toLinearMap.codRestrict _ (by
    intro v g
    exact DFunLike.congr_fun (hP g) v)
  have hs : π.comp (invariants ρ).subtype = LinearMap.id := by
    ext v
    change (∫ g, ρ g ∂haar b) v.val = v.val
    rw [ContinuousLinearMap.integral_apply hi]
    simp [show ∀ g, ρ g v.val = v.val from v.property]
  let tr := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ U).comp (ContinuousLinearMap.coeLM ℂ))
  change (∫ g, tr (ρ g) ∂haar b) = _
  rw [tr.integral_comp_comm hi]
  change LinearMap.trace ℂ U ((invariants ρ).subtype.comp π) = _
  rw [LinearMap.trace_comp_comm', hs, LinearMap.trace_id]

end Average

theorem trace_bound (g : SU b) : ‖g.val.trace‖ ≤ b := by
  calc
    _ ≤ ∑ i, ‖g.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin b, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_bound g i i
    _ = _ := by simp

open ArithmeticFunction in
def wittSum (q : ℕ) (g : SU b) : ℂ :=
  ∑ d ∈ q.divisors, (moebius d : ℂ) * (g.val ^ d).trace ^ (q / d)

theorem wittSum_error {q : ℕ} (hb : 2 ≤ b) (hq : 0 < q) (g : SU b) :
    ‖wittSum q g - g.val.trace ^ q‖ ≤ q * Real.sqrt ((b : ℝ) ^ q) := by
  let f := fun d : ℕ => (ArithmeticFunction.moebius d : ℂ) * (g.val ^ d).trace ^ (q / d)
  let s := q.divisors.erase 1
  have hs : s ⊆ Finset.Icc 1 q := by
    intro d hd
    have hd' := (Finset.mem_erase.mp hd).2
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd', Nat.divisor_le hd'⟩
  have hcard : s.card ≤ q := by simpa [Nat.card_Icc] using Finset.card_le_card hs
  have hone : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hq.ne'⟩
  have he : wittSum q g - g.val.trace ^ q = ∑ d ∈ s, f d := by
    rw [sub_eq_iff_eq_add]
    simpa [f, s, wittSum] using (Finset.sum_erase_add _ f hone).symm
  rw [he]
  calc
    _ ≤ ∑ d ∈ s, ‖f d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ s, Real.sqrt ((b : ℝ) ^ q) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hpos := (Finset.mem_Icc.mp (hs hd)).1
      have hne := (Finset.mem_erase.mp hd).1
      have h2 : 2 ≤ d := by omega
      have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have ht : ‖(g.val ^ d).trace‖ ≤ b := trace_bound (g ^ d)
      simp only [f, norm_mul, norm_pow]
      refine (mul_le_mul hμ (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity)
        zero_le_one).trans ?_
      rw [one_mul, Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega))
        ((Nat.mul_le_mul_left _ h2).trans (Nat.div_mul_le_self q d))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)

abbrev Word (b q : ℕ) := Fin q → Fin b

section TensorAction

variable {F : Type} [Field F] {q : ℕ}

def tensorMat (q : ℕ) (A : Matrix (Fin b) (Fin b) F) :
    Matrix (Word b q) (Word b q) F := Matrix.of fun w v => ∏ i, A (w i) (v i)

theorem tensorMat_mul (A B : Matrix (Fin b) (Fin b) F) :
    tensorMat q (A * B) = tensorMat q A * tensorMat q B := by
  ext w v
  simp only [tensorMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i j => A (w i) j * B j (v i))]
  simp only [Finset.prod_mul_distrib]

theorem tensorMat_one : tensorMat q (1 : Matrix (Fin b) (Fin b) F) = 1 := by
  ext w v
  by_cases h : w = v
  · subst v
    simp [tensorMat]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensorMat_trace (A : Matrix (Fin b) (Fin b) F) :
    (tensorMat q A).trace = A.trace ^ q := by
  have he := Fintype.prod_sum (fun (_ : Fin q) (j : Fin b) => A j j)
  simpa [Matrix.trace, tensorMat] using he.symm

end TensorAction

def tensorAction (b q : ℕ) : SU b →* ((Word b q → ℂ) →L[ℂ] (Word b q → ℂ)) where
  toFun g := LinearMap.toContinuousLinearMap (tensorMat q g.val).toLin'
  map_one' := by
    change LinearMap.toContinuousLinearMap (tensorMat q (1 : Matrix (Fin b) (Fin b) ℂ)).toLin' = _
    rw [tensorMat_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    change LinearMap.toContinuousLinearMap (tensorMat q (g.val * h.val)).toLin' = _
    rw [tensorMat_mul, Matrix.toLin'_mul]
    rfl

theorem tensorAction_continuous (b q : ℕ) : Continuous (tensorAction b q) := by
  apply continuous_clm_apply.mpr
  intro x
  apply continuous_pi
  intro w
  change Continuous (fun g : SU b => ∑ v, (∏ i, g.val (w i) (v i)) * x v)
  exact continuous_finsetSum _ fun v _ => (continuous_finsetProd _
    fun i _ => continuous_subtype_val.matrix_elem (w i) (v i)).mul continuous_const

theorem tensor_character (q : ℕ) (g : SU b) :
    character (tensorAction b q) g = g.val.trace ^ q := by
  change LinearMap.trace ℂ _ (tensorMat q g.val).toLin' = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Word b q)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', tensorMat_trace]

/-- Comparison of fixed dimensions for a representation satisfying the Witt character
identity and the full tensor power. -/
theorem compare_dimensions {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] {q : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (ρ : SU b →* (U →L[ℂ] U)) (hc : Continuous ρ)
    (hw : ∀ g, (q : ℂ) * character ρ g = wittSum q g) :
    ((Module.finrank ℂ (invariants (tensorAction b q)) : ℝ) -
      q * Real.sqrt ((b : ℝ) ^ q)) / q ≤ Module.finrank ℂ (invariants ρ) := by
  have hc₁ : Continuous (fun g : SU b => g.val.trace ^ q) :=
    continuous_subtype_val.matrix_trace.pow q
  have hc₂ : Continuous (fun g : SU b => wittSum q g) :=
    continuous_finsetSum _ fun d _ => continuous_const.mul
      ((continuous_subtype_val.pow d).matrix_trace.pow _)
  have hi₁ := hc₁.integrable_of_hasCompactSupport (μ := haar b)
    (HasCompactSupport.of_compactSpace _)
  have hi₂ := hc₂.integrable_of_hasCompactSupport (μ := haar b)
    (HasCompactSupport.of_compactSpace _)
  have herr : ‖∫ g : SU b, g.val.trace ^ q - wittSum q g ∂haar b‖ ≤
      q * Real.sqrt ((b : ℝ) ^ q) := by
    have h := norm_integral_le_of_norm_le_const (μ := haar b)
      (f := fun g : SU b => g.val.trace ^ q - wittSum q g)
      (Filter.Eventually.of_forall fun g => by
        rw [norm_sub_rev]
        exact wittSum_error hb hq g)
    simpa using h
  rw [integral_sub hi₁ hi₂] at herr
  simp_rw [← hw, ← tensor_character] at herr
  rw [integral_const_mul, average_character ρ hc,
    average_character _ (tensorAction_continuous b q)] at herr
  have h := (Complex.re_le_norm _).trans herr
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

section Tableaux

open Finset

def kernel (r j : ℕ) : ℝ :=
  if j ≤ r then ((r - j).factorial : ℝ)⁻¹ else 0

def shapeMat (c : Fin b → ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j => kernel (c i + i.val) j.val

theorem empty_det : (shapeMat (fun _ : Fin b => 0)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [shapeMat, kernel]
  · intro i j h
    simp [shapeMat, kernel, not_le.mpr (show i < j from h)]

theorem scaled_det (u : ℕ) :
    (∏ i : Fin b, ((u + i.val).factorial : ℝ)) *
      (shapeMat (fun _ : Fin b => u)).det =
    (Matrix.vandermonde fun i : Fin b => (i.val : ℝ)).det := by
  rw [← Matrix.det_mul_column,
    ← Matrix.det_vandermonde_add (fun i : Fin b => (i.val : ℝ)) (u : ℝ),
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
      (fun i => descPochhammer ℝ i) (fun i => descPochhammer_natDegree ℝ i)
      (fun i => monic_descPochhammer ℝ i)]
  congr 1
  ext i j
  simp only [shapeMat, Matrix.of_apply, kernel]
  rw [add_comm (i.val : ℝ), ← Nat.cast_add, descPochhammer_eval_eq_descFactorial]
  split_ifs with hj
  · rw [← div_eq_mul_inv, div_eq_iff (by positivity), mul_comm, ← Nat.cast_mul,
      Nat.factorial_mul_descFactorial hj]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hj)]
    simp

theorem rectangle_det (b u : ℕ) :
    (shapeMat (fun _ : Fin b => u)).det =
    ∏ i ∈ range b, (i.factorial : ℝ) / ((u + i).factorial : ℝ) := by
  have h := (scaled_det (b := b) u).trans (scaled_det (b := b) 0).symm
  simp only [empty_det, mul_one, zero_add] at h
  rw [← Fin.prod_univ_eq_prod_range (fun i => (i.factorial : ℝ) / ((u+i).factorial : ℝ)),
    prod_div_distrib, eq_div_iff (by positivity), mul_comm]
  exact h

def lower (c : Fin b → ℕ) (i : Fin b) : Fin b → ℕ :=
  Function.update c i (c i - 1)

theorem kernel_step (n j : ℕ) :
    (if n = 0 then 0 else kernel (n-1) j) = ((n : ℝ) - j) * kernel n j := by
  rcases lt_trichotomy n j with h | rfl | h
  · simp [kernel, Nat.not_le.mpr h, show ¬j ≤ n - 1 by omega]
  · by_cases hn : n = 0
    · simp [hn]
    simp [hn, kernel, show ¬n ≤ n - 1 by omega]
  · have he : (n : ℝ) - j = ↑(n - 1 - j + 1) := by
      rw [show n - 1 - j + 1 = n - j by omega, Nat.cast_sub h.le]
    simp only [kernel, show n ≠ 0 by omega, ite_false, show j ≤ n-1 by omega, ite_true,
      h.le, he, show n - j = n - 1 - j + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    field_simp

def stepMat (c : Fin b → ℕ) (i : Fin b) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun k j => if k = i then
    ((↑(c i + i.val) : ℝ) - j.val) * shapeMat c i j else shapeMat c k j

/-- Expanding the determinant, the shifts by the row indices cancel the
permuted column indices in each term. -/
theorem step_sum (c : Fin b → ℕ) :
    (∑ i, (stepMat c i).det) = (↑(∑ i, c i) : ℝ) * (shapeMat c).det := by
  have hex (A : Matrix (Fin b) (Fin b) ℝ) :
      A.det = ∑ σ : Equiv.Perm (Fin b), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp_rw [hex]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let d := fun i : Fin b => (↑(c i + i.val) : ℝ) - (σ i).val
  have hd : ∑ i, d i = (↑(∑ i, c i) : ℝ) := by
    simp only [d, Nat.cast_add, sum_sub_distrib, sum_add_distrib, Nat.cast_sum]
    rw [Equiv.sum_comp σ (fun i : Fin b => (i.val : ℝ)), add_sub_cancel_right]
  have hp (i : Fin b) : (∏ k, stepMat c i k (σ k)) =
      d i * ∏ k, shapeMat c k (σ k) := by
    rw [← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase univ (fun k => shapeMat c k (σ k)) (mem_univ i), ← mul_assoc]
    congr 1
    · simp [stepMat, d]
    · exact prod_congr rfl fun k hk => by simp [stepMat, (mem_erase.mp hk).1]
  simp_rw [hp]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hd]
  ring

def Removable (c : Fin b → ℕ) (i : Fin b) : Prop :=
  0 < c i ∧ ∀ j, j < i → c j < c i

theorem step_eq (c : Fin b → ℕ) (i : Fin b) (hi : 0 < c i) :
    stepMat c i = shapeMat (lower c i) := by
  ext k j
  by_cases h : k = i
  · subst k
    simp only [stepMat, shapeMat, Matrix.of_apply, ite_true, lower, Function.update_self,
      ← kernel_step, ite_eq_right (show c i + i.val ≠ 0 by omega),
      show c i + i.val - 1 = c i - 1 + i.val by omega]
  · simp [stepMat, shapeMat, lower, h]

theorem step_zero {c : Fin b → ℕ} (hc : Monotone c) (i : Fin b)
    (hi : ¬ Removable c i) : (stepMat c i).det = 0 := by
  by_cases h : i.val = 0
  · have h0 : c i = 0 := by
      by_contra hn
      exact hi ⟨Nat.pos_of_ne_zero hn, fun j hj => by omega⟩
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [stepMat, Matrix.of_apply, ite_true, shapeMat, ← kernel_step, h, h0,
      Nat.zero_add]
  let j : Fin b := ⟨i.val - 1, by omega⟩
  have hj : j.val = i.val - 1 := rfl
  have hji : j < i := by omega
  have he : c j = c i := by
    refine le_antisymm (hc hji.le) (le_of_not_gt fun hlt => ?_)
    exact hi ⟨by omega, fun k hk => lt_of_le_of_lt (hc (show k ≤ j by omega)) hlt⟩
  apply Matrix.det_zero_of_row_eq hji.ne
  funext k
  simp only [stepMat, shapeMat, Matrix.of_apply, ite_eq_right hji.ne, ite_true, ← kernel_step,
    ite_eq_right (show c i + i.val ≠ 0 by omega), show c i + i.val - 1 = c j + j.val by omega]

variable {q u : ℕ}

/-- Rows are numbered from shortest to longest. Positions in each column
are ordered by their row labels. -/
def Good (c : Fin b → ℕ) (w : Word b q) : Prop :=
  ∃ t : Fin q → ℕ, (∀ k, t k < c (w k)) ∧
    ∀ k l, k < l → t k = t l → w k < w l

def prepend (i : Fin b) (w : Word b q) : Word b (q+1) := Fin.cons i w

theorem prepend_good {c : Fin b → ℕ} {i : Fin b} (hi : Removable c i)
    {w : Word b q} (hw : Good (lower c i) w) : Good c (prepend i w) := by
  obtain ⟨t, ht, hord⟩ := hw
  have hp := hi.1
  refine ⟨Fin.cons (c i - 1) t, ?_, ?_⟩
  · intro k
    cases k using Fin.cases with
    | zero => simp [prepend]; omega
    | succ k =>
      simp only [prepend, Fin.cons_succ]
      have hk := ht k
      by_cases h : w k = i
      · simp only [h, lower, Function.update_self] at hk
        rw [h]
        omega
      · simpa [lower, h] using hk
  · intro k l hkl he
    cases l using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero k hkl)
    | succ l =>
      cases k using Fin.cases with
      | succ k =>
        simp only [Fin.cons_succ] at he
        simpa [prepend] using hord k l (Fin.succ_lt_succ_iff.mp hkl) he
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ] at he
        simp only [prepend, Fin.cons_zero, Fin.cons_succ]
        have hl := ht l
        rcases lt_trichotomy (w l) i with h | h | h
        · simp [lower, h.ne] at hl
          have := hi.2 _ h
          omega
        · simp [lower, h] at hl
          omega
        · exact h

theorem lower_mono {c : Fin b → ℕ} (hc : Monotone c) {i : Fin b}
    (hi : Removable c i) : Monotone (lower c i) := by
  intro j k hjk
  rcases hjk.eq_or_lt with rfl | h
  · exact le_rfl
  have he := hc hjk
  by_cases hk : k = i
  · subst k
    have := hi.2 j h
    simp [lower, h.ne]
    omega
  by_cases hj : j = i
  · subst j
    simp [lower, hk]
    omega
  simpa [lower, hj, hk] using he

theorem lower_sum {c : Fin b → ℕ} (hs : ∑ i, c i = q+1) {i : Fin b}
    (hi : Removable c i) : ∑ j, lower c i j = q := by
  rw [← add_sum_erase univ _ (mem_univ i)] at hs ⊢
  have he : ∑ j ∈ univ.erase i, lower c i j = ∑ j ∈ univ.erase i, c j :=
    sum_congr rfl fun j hj => by simp [lower, (mem_erase.mp hj).1]
  rw [he]
  simp only [lower, Function.update_self]
  have := hi.1
  omega

/-- Remove a corner, prepend its row number, and keep its column as a witness.
The first letter makes these families disjoint. In the determinant recurrence
the inadmissible removals have a zero row or a pair of equal rows. -/
theorem tableaux (q : ℕ) (c : Fin b → ℕ) (hc : Monotone c) (hs : ∑ i, c i = q) :
    ∃ s : Finset (Word b q), (∀ w ∈ s, Good c w) ∧
      (s.card : ℝ) = q.factorial * (shapeMat c).det := by
  classical
  induction q generalizing c with
  | zero =>
    have he : c = fun _ => 0 := funext fun i =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (c j))).mp hs i (mem_univ _)
    subst c
    refine ⟨{Fin.elim0}, fun _ _ => ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩, ?_⟩
    simp [empty_det]
  | succ q ih =>
    have aux (i : Fin b) : ∃ t : Finset (Word b (q+1)),
        (∀ w ∈ t, w 0 = i ∧ Good c w) ∧ (t.card : ℝ) = q.factorial * (stepMat c i).det := by
      by_cases hi : Removable c i
      · obtain ⟨s, hw, he⟩ := ih _ (lower_mono hc hi) (lower_sum hs hi)
        refine ⟨s.image (prepend i), ?_, ?_⟩
        · intro w h
          obtain ⟨v, hv, rfl⟩ := mem_image.mp h
          exact ⟨by simp [prepend], prepend_good hi (hw v hv)⟩
        · rw [step_eq _ _ hi.1, card_image_of_injective, he]
          intro x y h
          funext k
          simpa [prepend] using congrFun h k.succ
      · exact ⟨∅, by simp [step_zero hc i hi]⟩
    choose t ht ht' using aux
    have hdis : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint t := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun w hi hj =>
        hij ((ht i w hi).1.symm.trans (ht j w hj).1)
    refine ⟨univ.disjiUnion t hdis, ?_, ?_⟩
    · intro w hw
      obtain ⟨i, _, hi⟩ := mem_disjiUnion.mp hw
      exact (ht i w hi).2
    · rw [card_disjiUnion, Nat.cast_sum]
      simp_rw [ht']
      rw [← Finset.mul_sum, step_sum, hs, Nat.factorial_succ, Nat.cast_mul]
      ring

structure Filling (u : ℕ) (w : Word b q) where
  pos : Fin u × Fin b ≃ Fin q
  row : ∀ j a, w (pos (j, a)) = a
  order : ∀ j, StrictMono fun a => pos (j, a)

theorem filling_of_good {w : Word b (b*u)} (hw : Good (fun _ => u) w) :
    Nonempty (Filling u w) := by
  obtain ⟨t, ht, ho⟩ := hw
  let f : Fin (b*u) → Fin u × Fin b := fun k => (⟨t k, ht k⟩, w k)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [mul_comm]⟩
    intro k l he
    have hc : t k = t l := congrArg (fun z => z.1.val) he
    have hr : w k = w l := congrArg Prod.snd he
    rcases lt_trichotomy k l with h | h | h
    · exact False.elim ((ho k l h hc).ne hr)
    · exact h
    · exact False.elim ((ho l k h hc.symm).ne hr.symm)
  let e := (Equiv.ofBijective f hbij).symm
  have he (j : Fin u) (a : Fin b) : f (e (j, a)) = (j, a) := e.symm_apply_apply _
  have hr (j a) : w (e (j, a)) = a := congrArg Prod.snd (he j a)
  refine ⟨e, hr, ?_⟩
  intro j a a' ha
  change e (j, a) < e (j, a')
  by_contra! h
  rcases h.eq_or_lt with h | h
  · exact ha.ne (congrArg Prod.snd (e.injective h.symm))
  have hc (a) : t (e (j, a)) = j.val := congrArg (fun z => z.1.val) (he j a)
  have h' := ho _ _ h ((hc a').trans (hc a).symm)
  rw [hr, hr] at h'
  exact ha.asymm h'

end Tableaux

section Columns

open Finset

variable {q u : ℕ} (e : Fin u × Fin b ≃ Fin q) {F : Type} [Field F]

def columns (A : Matrix (Fin b) (Fin b) F) (x : Word b q) : F :=
  ∏ j : Fin u, (A.submatrix (fun a => x (e (j, a))) id).det

def permWord (σ : Fin u → Equiv.Perm (Fin b)) (k : Fin q) : Fin b :=
  σ (e.symm k).1 (e.symm k).2

theorem columns_sum (A : Matrix (Fin b) (Fin b) F) (x : Word b q) :
    columns e A x = ∑ σ : Fin u → Equiv.Perm (Fin b),
      (∏ j, (↑(↑(Equiv.Perm.sign (σ j)) : ℤ) : F)) * tensorMat q A x (permWord e σ) := by
  have hex (M : Matrix (Fin b) (Fin b) F) :
      M.det = ∑ σ : Equiv.Perm (Fin b), (↑(↑(Equiv.Perm.sign σ) : ℤ) : F) *
        ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  unfold columns
  simp_rw [hex]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]
  congr 1
  unfold tensorMat
  rw [Matrix.of_apply, ← Equiv.prod_comp e, Fintype.prod_prod_type]
  simp [permWord]

theorem columns_action (A : Matrix (Fin b) (Fin b) F) (hA : A.det = 1) :
    (tensorMat q A).mulVec (columns e 1) = columns e 1 := by
  funext x
  have he : columns e A x = columns e (1 : Matrix (Fin b) (Fin b) F) x := by
    refine prod_congr rfl fun j _ => ?_
    let f := fun a : Fin b => x (e (j, a))
    have hm : A.submatrix f id = (1 : Matrix (Fin b) (Fin b) F).submatrix f id * A := by
      ext i k
      change A (f i) k = ∑ z, (1 : Matrix (Fin b) (Fin b) F) (f i) z * A z k
      simp [Matrix.one_apply]
    rw [hm, Matrix.det_mul, hA, mul_one]
  rw [← he, columns_sum]
  simp only [Matrix.mulVec, dotProduct, columns_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [← mul_assoc, mul_comm (tensorMat q A x _), mul_assoc]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, tensorMat_one, Matrix.mul_one]

theorem columns_pivot {w : Word b q} (p : Filling u w) :
    columns p.pos (1 : Matrix (Fin b) (Fin b) F) w = 1 := by
  refine prod_eq_one fun j _ => ?_
  have hf : (fun a => w (p.pos (j, a))) = id := funext (p.row j)
  rw [hf, Matrix.submatrix_id_id, Matrix.det_one]

theorem columns_zero {w x : Word b q} (p : Filling u w) (h : toLex x < toLex w) :
    columns p.pos (1 : Matrix (Fin b) (Fin b) F) x = 0 := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain ⟨⟨j, a⟩, rfl⟩ := p.pos.surjective k
  change x (p.pos (j, a)) < w (p.pos (j, a)) at hlt
  rw [p.row] at hlt
  let a' := x (p.pos (j, a))
  have he : x (p.pos (j, a')) = a' := (hk _ (p.order j hlt)).trans (p.row _ _)
  refine prod_eq_zero (mem_univ j) (Matrix.det_zero_of_row_eq hlt.ne ?_)
  change (1 : Matrix (Fin b) (Fin b) F) (x (p.pos (j, a'))) =
    (1 : Matrix (Fin b) (Fin b) F) a'
  rw [he]

end Columns

theorem tensor_lower (b u : ℕ) :
    ((b*u).factorial : ℝ) *
      (∏ a ∈ Finset.range b, (a.factorial : ℝ) / ((u+a).factorial : ℝ)) ≤
    (Module.finrank ℂ (invariants (tensorAction b (b*u))) : ℝ) := by
  classical
  obtain ⟨s, hs, he⟩ := tableaux (b*u) (fun _ : Fin b => u) monotone_const (by simp)
  rw [← rectangle_det, ← he]
  let p : ∀ w : s, Filling u w.val := fun w => (filling_of_good (hs _ w.property)).some
  let v : s → invariants (tensorAction b (b*u)) := fun w =>
    ⟨columns (p w).pos 1, fun g => columns_action (p w).pos g.val g.property.2⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    by_contra hne
    let t := Finset.univ.filter (fun j => f j ≠ 0)
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image t (fun w => toLex w.val)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    have hsum := congrArg (fun x : invariants (tensorAction b (b*u)) => x.val j.val) hf
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single j] at hsum
    · exact (Finset.mem_filter.mp hj).2 (by simpa [v, columns_pivot] using hsum)
    · intro k _ hkj
      by_cases hk : f k = 0
      · rw [hk, zero_mul]
      have hlt : toLex j.val < toLex k.val := lt_of_le_of_ne
        (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
        (fun h => hkj (Subtype.ext (toLex.injective h.symm)))
      simp [v, columns_zero (p k) hlt]
    · simp
  have hn := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hn
  exact_mod_cast hn

theorem bound_of_witt {b u : ℕ} (hb : 2 ≤ b) (hu : 0 < u)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    (ρ : SU b →* (U →L[ℂ] U)) (hc : Continuous ρ)
    (hw : ∀ g, ((b*u : ℕ) : ℂ) * character ρ g = wittSum (b*u) g) :
    (((b*u).factorial : ℝ) *
      (∏ a ∈ Finset.range b, (a.factorial : ℝ) / ((u+a).factorial : ℝ)) -
      ((b*u : ℕ) : ℝ) * Real.sqrt ((b : ℝ) ^ (b*u))) / ((b*u : ℕ) : ℝ) ≤
    (Module.finrank ℂ (invariants ρ) : ℝ) := by
  refine le_trans ?_ (compare_dimensions hb (Nat.mul_pos (by omega) hu) ρ hc hw)
  exact div_le_div_of_nonneg_right (sub_le_sub (tensor_lower b u) le_rfl) (by positivity)



section Dynkin

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]



def comm (a : (TensorAlgebra F V)) : Module.End F (TensorAlgebra F V) := LinearMap.mulLeft F a - LinearMap.mulRight F a

theorem comm_apply (a x : (TensorAlgebra F V)) : comm a x = a*x - x*a := rfl

/-- Represent a tensor a ⊗ x by the operator sending f to f(a) x. This lets us
extract coefficients and multiply the two factors with the same construction. -/
def pairZ (a x : (TensorAlgebra F V)) : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) where
  toFun f := f a * x
  map_add' _ _ := add_mul _ _ _
  map_smul' c f := by simp

theorem pairZ_apply (a x : (TensorAlgebra F V)) (f : Module.End F (TensorAlgebra F V)) : pairZ a x f = f a * x := rfl

def shiftZ (a : (TensorAlgebra F V)) (z : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) where
  toFun f := z (f.comp (comm a)) + z ((LinearMap.mulRight F a).comp f)
  map_add' f g := by simp [LinearMap.add_comp, LinearMap.comp_add]; abel
  map_smul' c f := by simp [LinearMap.smul_comp, LinearMap.comp_smul, smul_add]

theorem shiftZ_apply (a : (TensorAlgebra F V)) (z : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) (f : Module.End F (TensorAlgebra F V)) :
    shiftZ a z f = z (f.comp (comm a)) + z ((LinearMap.mulRight F a).comp f) := rfl

theorem shiftZ_pair (a x y : (TensorAlgebra F V)) :
    shiftZ a (pairZ x y) = pairZ (comm a x) y + pairZ x (a*y) := by
  ext f
  simp [shiftZ_apply, pairZ_apply, mul_assoc]

def nextZ : V →ₗ[F] Module.End F ((Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) × (TensorAlgebra F V)) where
  toFun v := {
    toFun := fun p => (pairZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) p.2 + shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) p.1, (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * p.2)
    map_add' := by
      intro p r
      ext f
      · simp [pairZ_apply, shiftZ_apply, mul_add]; abel
      · simp [mul_add]
    map_smul' := by
      intro c p
      ext f
      · simp [pairZ_apply, shiftZ_apply, smul_add]
      · simp }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro p
    ext f
    · have h : comm ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v + (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) w) = comm ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) + comm ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) w) := by
        ext a
        simp [comm_apply, add_mul, mul_add]
        abel
      simp [pairZ_apply, shiftZ_apply, h, LinearMap.comp_add, LinearMap.add_comp,
        show LinearMap.mulRight F ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v + (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) w) =
          LinearMap.mulRight F ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) + LinearMap.mulRight F ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) w) by ext; simp [mul_add], add_mul]
      abel
    · simp [add_mul]
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro p
    ext f
    · have h : comm (c • (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) = c • comm ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) := by
        ext a
        simp [comm_apply, smul_sub]
      simp [pairZ_apply, shiftZ_apply, h, LinearMap.comp_smul, LinearMap.smul_comp,
        show LinearMap.mulRight F (c • (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) =
          c • LinearMap.mulRight F ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) by ext; simp, smul_add]
    · simp

def stateZ : (TensorAlgebra F V) →ₗ[F] (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) × (TensorAlgebra F V) :=
  (LinearMap.applyₗ ((0, 1) : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) × (TensorAlgebra F V))).comp
    (TensorAlgebra.lift F nextZ).toLinearMap

/-- Split a word over its nonempty subsequences. The first factor is the
right-nested bracket of the selected letters, the second is the remaining word.
In the recursion the leading letter can form a singleton, bracket with a
nonempty selection, or multiply the remaining word on the left. -/
def splitZ : (TensorAlgebra F V) →ₗ[F] (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) := (LinearMap.fst F _ _).comp stateZ

theorem stateZ_cons (v : V) (x : (TensorAlgebra F V)) :
    stateZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * x) = nextZ v (stateZ x) := by
  simp [stateZ, TensorAlgebra.lift_ι_apply]

theorem stateZ_snd {n : ℕ} {x : (TensorAlgebra F V)} (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) :
    (stateZ x).2 = x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Prod.smul_snd]
    simp [stateZ]
  | add _ _ _ _ _ h k => simp [h, k]
  | mem_mul _ hm _ x _ h =>
    obtain ⟨v, rfl⟩ := hm
    rw [stateZ_cons]
    exact congrArg ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * ·) h

theorem splitZ_cons (v : V) {n : ℕ} {x : (TensorAlgebra F V)} (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) :
    splitZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * x) = pairZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) x + shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) (splitZ x) := by
  change (stateZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * x)).1 = _
  rw [stateZ_cons]
  change pairZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) (stateZ x).2 + shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) (splitZ x) = _
  rw [stateZ_snd hx]

inductive LieTerm : ℕ → (TensorAlgebra F V) → Prop
  | gen (v : V) : LieTerm 1 ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v)
  | ad {d : ℕ} {a : (TensorAlgebra F V)} (v : V) (ha : LieTerm d a) : LieTerm (d+1) (comm ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) a)

variable {d n m : ℕ} {a x : TensorAlgebra F V}

theorem mul_deg (ha : a ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ d) (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : a*x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ (d+n) := by
  rw [pow_add]
  exact Submodule.mul_mem_mul ha hx

theorem inc_deg (v : V) : (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ 1 := by
  rw [pow_one]
  exact LinearMap.mem_range_self _ _

theorem LieTerm.deg (ha : LieTerm d a) : a ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ d := by
  induction ha with
  | gen v => exact inc_deg v
  | @ad d a v _ ih =>
    apply Submodule.sub_mem
    · rw [Nat.add_comm]; exact mul_deg (inc_deg v) ih
    · exact mul_deg ih (inc_deg v)

theorem LieTerm.pos (ha : LieTerm d a) : 0 < d := by cases ha <;> omega

inductive Pairs (n : ℕ) : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V) → Prop
  | zero : Pairs n 0
  | add {z y : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)} (hz : Pairs n z) (hy : Pairs n y) : Pairs n (z+y)
  | pair {d k : ℕ} {a x : (TensorAlgebra F V)} (ha : LieTerm d a) (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ k)
      (he : d+k = n) : Pairs n (pairZ a x)

theorem shift_add (a : (TensorAlgebra F V)) (z z' : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) :
    shiftZ a (z + z') = shiftZ a z + shiftZ a z' := by
  ext f
  simp [shiftZ_apply]
  abel

theorem splitZ_pairs (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : Pairs n (splitZ x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show splitZ (1 : (TensorAlgebra F V)) = 0 by
      simp [splitZ, stateZ], smul_zero]
    exact .zero
  | add _ _ _ _ _ h k => rw [map_add]; exact .add h k
  | mem_mul _ hm i y hy h =>
    obtain ⟨v, rfl⟩ := hm
    rw [splitZ_cons v hy]
    refine .add (.pair (.gen v) hy (by omega)) ?_
    clear hy
    generalize splitZ y = z at *
    induction h with
    | zero => rw [show shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) 0 = 0 by ext; simp [shiftZ_apply]]; exact .zero
    | add _ _ h k => rw [shift_add]; exact .add h k
    | pair ha hx _ =>
      rw [shiftZ_pair]
      exact .add (.pair (.ad v ha) hx (by omega)) (.pair ha (mul_deg (inc_deg v) hx) (by omega))

theorem splitZ_degree (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : splitZ x LinearMap.id = n • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show splitZ (1 : (TensorAlgebra F V)) = 0 by
      simp [splitZ, stateZ]]
    simp
  | add _ _ _ _ _ h k => simp [h, k, smul_add]
  | mem_mul _ hm i y hy h =>
    obtain ⟨v, rfl⟩ := hm
    rw [splitZ_cons v hy, LinearMap.add_apply, pairZ_apply, LinearMap.id_apply]
    have he : shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) (splitZ y) LinearMap.id = (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * splitZ y LinearMap.id := by
      have hp := splitZ_pairs hy
      generalize splitZ y = z at *
      clear h
      induction hp with
      | zero => simp [shiftZ_apply]
      | add _ _ h k => simp [shift_add, h, k, mul_add]
      | pair _ _ _ => simp [shiftZ_pair, pairZ_apply, comm_apply, sub_mul, mul_assoc]
    rw [he, h, succ_nsmul, add_comm, mul_smul_comm]

theorem shift_comm (a y : (TensorAlgebra F V)) (z : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) :
    shiftZ a (shiftZ y z) - shiftZ y (shiftZ a z) = shiftZ (comm a y) z := by
  ext f
  have h₁ : comm (comm a y) = (comm a).comp (comm y) - (comm y).comp (comm a) := by
    ext w
    simp [comm_apply]
    noncomm_ring
  have h₂ : LinearMap.mulRight F (comm a y) =
      (LinearMap.mulRight F y).comp (LinearMap.mulRight F a) -
      (LinearMap.mulRight F a).comp (LinearMap.mulRight F y) := by
    ext w
    simp [comm_apply, mul_sub, mul_assoc]
  simp only [LinearMap.sub_apply, shiftZ_apply, h₁, h₂, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.comp_assoc, map_sub]
  abel

theorem LieTerm.split_mul (ha : LieTerm d a) (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) :
    splitZ (a*x) = d • pairZ a x + shiftZ a (splitZ x) := by
  induction ha generalizing n x with
  | gen v => rw [one_smul, splitZ_cons v hx]
  | @ad d a v ha ih =>
    rw [comm_apply, sub_mul, map_sub, mul_assoc, mul_assoc,
        splitZ_cons v (mul_deg ha.deg hx), ih hx, ih (mul_deg (inc_deg v) hx),
        splitZ_cons v hx, shift_add, shift_add, shiftZ_pair]
    have h (z : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) : shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) (d • z) = d • shiftZ ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) z := by
      ext f
      simp [shiftZ_apply, smul_add]
    rw [h, shiftZ_pair, smul_add, ← comm_apply, ← shift_comm, succ_nsmul]
    have he : pairZ (comm a ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v)) x = -pairZ (comm ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) a) x := by
      ext f
      simp [pairZ_apply, comm_apply, sub_mul]
    rw [he]
    abel

variable (B : Module.Basis (Fin b) F V)

def wordsEquiv := (TensorAlgebra.equivFreeAlgebra B).trans
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

def mon (w : Word b n) : (TensorAlgebra F V) :=
  (wordsEquiv B).symm (MonoidAlgebra.single (.ofList (List.ofFn w)) 1)

def cf (w : Word b n) : (TensorAlgebra F V) →ₗ[F] F :=
  (Finsupp.lapply (FreeMonoid.ofList (List.ofFn w))).comp
    ((MonoidAlgebra.coeffLinearEquiv _).toLinearMap.comp (wordsEquiv B).toLinearMap)

theorem mon_zero (w : Word b 0) : mon B w = 1 := by
  apply (wordsEquiv B).injective
  simp [mon]
  rfl

theorem mon_cons (w : Word b (n+1)) :
    mon B w = (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) (B (w 0)) * mon B (fun j => w j.succ) := by
  have he (i : Fin b) : wordsEquiv B ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) (B i)) =
      MonoidAlgebra.single (FreeMonoid.of i) 1 := by
    simp [wordsEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  apply (wordsEquiv B).injective
  simp [mon, he, List.ofFn_succ, FreeMonoid.ofList_cons]

theorem cf_mon (w v : Word b n) : cf B w (mon B v) = if v = w then 1 else 0 := by
  classical
  change (wordsEquiv B (mon B v)).coeff _ = _
  rw [mon, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [List.ofFn_injective.eq_iff]

theorem mon_deg (w : Word b n) : mon B w ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n := by
  induction n with
  | zero => rw [mon_zero, pow_zero]; exact Submodule.one_le.mp le_rfl
  | succ n ih =>
    rw [mon_cons, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ih _)

theorem word_induction {P : (TensorAlgebra F V) → Prop} (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n)
    (add : ∀ y z, P y → P z → P (y+z)) (smul : ∀ (r : F) y, P y → P (r • y))
    (zero : P 0) (basis : ∀ w : Word b n, P (mon B w)) : P x := by
  induction hx using Submodule.pow_induction_on_left' generalizing P with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    apply smul
    simpa [mon_zero] using basis Fin.elim0
  | add y z i _ _ hy hz' => exact add _ _ (hy add smul zero basis) (hz' add smul zero basis)
  | mem_mul _ hm i y _ ih =>
    obtain ⟨v, rfl⟩ := hm
    refine ih (P := fun x => P ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v * x)) (by
      intro a b ha hb
      rw [mul_add]
      exact add _ _ ha hb) (by
      intro r a ha
      rw [mul_smul_comm]
      exact smul _ _ ha) (by simpa) ?_
    intro w
    rw [← B.sum_repr v, map_sum, Finset.sum_mul]
    apply Finset.sum_induction _ _ add zero
    intro j _
    rw [map_smul, smul_mul_assoc]
    apply smul
    simpa [mon_cons, prepend] using basis (prepend j w)

theorem cf_other (w : Word b d) (hn : d ≠ n) (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : cf B w x = 0 := by
  classical
  refine word_induction B (P := fun x => cf B w x = 0) hx (by intros; simp_all)
    (by intros; simp_all) (map_zero _) ?_
  intro v
  have hne : FreeMonoid.ofList (List.ofFn v) ≠ FreeMonoid.ofList (List.ofFn w) := by
    intro h
    have := congrArg (fun l => l.toList.length) h
    simp at this
    omega
  change (wordsEquiv B (mon B v)).coeff _ = _
  rw [mon, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right hne]

def proj (d : ℕ) : Module.End F (TensorAlgebra F V) :=
  ∑ w : Word b d, (cf B w).smulRight (mon B w)

theorem proj_apply (d : ℕ) (x : (TensorAlgebra F V)) :
    proj B d x = ∑ w : Word b d, cf B w x • mon B w := by
  simp [proj, LinearMap.sum_apply]

theorem proj_deg (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : proj B n x = x := by
  refine word_induction B (P := fun x => proj B n x = x) hx (fun y z h k => by rw [map_add, h, k])
    (fun r y h => by rw [map_smul, h]) (map_zero _) ?_
  intro w
  simp [proj_apply, cf_mon, ite_smul]

theorem proj_other (hn : d ≠ n) (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : proj B d x = 0 := by
  simp [proj_apply, fun w : Word b d => cf_other B w hn hx]

def tr (n : ℕ) (f : Module.End F (TensorAlgebra F V)) : F :=
  ∑ w : Word b n, cf B w (f (mon B w))

def Gr (n m : ℕ) (f : Module.End F (TensorAlgebra F V)) := ∀ ⦃x⦄, x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n → f x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ m

theorem tr_cycle {f g : Module.End F (TensorAlgebra F V)} (hf : Gr n m f) (hg : Gr m n g) :
    tr B n (g.comp f) = tr B m (f.comp g) := by
  unfold tr
  simp only [LinearMap.comp_apply]
  conv_lhs =>
    enter [2, w, 2, 2]
    rw [← proj_deg B (hf (mon_deg B w))]
  conv_rhs =>
    enter [2, w, 2, 2]
    rw [← proj_deg B (hg (mon_deg B w))]
  simp only [proj_apply, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => mul_comm _ _

def dyn (n : ℕ) : Module.End F (TensorAlgebra F V) := (LinearMap.applyₗ (proj B n)).comp splitZ

def extract (w : Word b d) : Module.End F (TensorAlgebra F V) :=
  (LinearMap.applyₗ ((cf B w).smulRight 1)).comp splitZ

theorem extract_deg (w : Word b d) : Gr n (n-d) (extract B w) := by
  intro y hy
  change splitZ y _ ∈ _
  have hp := splitZ_pairs hy
  generalize splitZ y = z at *
  induction hp with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | @pair e k a x ha hx he =>
    rw [pairZ_apply, LinearMap.smulRight_apply, smul_mul_assoc, one_mul]
    by_cases h : d = e
    · rw [show n-d = k by omega]
      exact Submodule.smul_mem _ _ hx
    · rw [cf_other B w h ha.deg, zero_smul]
      exact Submodule.zero_mem _

def liePart (F V : Type) [Field F] [AddCommGroup V] [Module F V] (d : ℕ) :
    Submodule F (TensorAlgebra F V) := Submodule.span F {a | LieTerm d a}

theorem lie_deg : liePart F V d ≤ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ d := by
  exact Submodule.span_le.mpr fun _ ha => LieTerm.deg ha

theorem scalar_deg {y : (TensorAlgebra F V)} (hy : y ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ 0) : ∃ r : F, y = r • (1 : (TensorAlgebra F V)) := by
  rw [pow_zero] at hy
  obtain ⟨r, hr⟩ := hy
  exact ⟨r, hr.symm⟩

theorem dyn_mem (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : dyn B n x ∈ liePart F V n := by
  change splitZ x (proj B n) ∈ _
  have hp := splitZ_pairs hx
  generalize splitZ x = z at *
  induction hp with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | @pair d k a y ha hy he =>
    rw [pairZ_apply]
    by_cases h : n = d
    · subst d
      rw [proj_deg B ha.deg]
      rw [show k = 0 by omega] at hy
      obtain ⟨r, rfl⟩ := scalar_deg hy
      rw [mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    · rw [proj_other B h ha.deg, zero_mul]
      exact Submodule.zero_mem _

theorem extract_mul (w : Word b d) (ha : a ∈ liePart F V d) (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) :
    extract B w (a*x) = d • (cf B w a • x) + a * extract B w x := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add y z _ _ h k => rw [add_mul, map_add, h, k, map_add, add_smul, smul_add, add_mul]; abel
  | smul r y _ h => simp [h, smul_add, smul_smul]
  | mem y hy =>
    change LieTerm d y at hy
    let l := (cf B w).smulRight (1 : (TensorAlgebra F V))
    change splitZ (y*x) l = _ + y * splitZ x l
    rw [hy.split_mul hx, LinearMap.add_apply, LinearMap.smul_apply, pairZ_apply]
    have he : l y * x = cf B w y • x := by simp [l]
    rw [he]
    congr 1
    have hp := splitZ_pairs hx
    generalize splitZ x = z at *
    induction hp with
    | zero => simp [shiftZ_apply]
    | add _ _ h k => simp [shift_add, h, k, mul_add]
    | @pair e k z t hz ht _ =>
      have hne : d ≠ d + e := by have := hz.pos; omega
      have hm : comm y z ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ (d+e) := by
        apply Submodule.sub_mem _ (mul_deg hy.deg hz.deg)
        rw [Nat.add_comm]
        exact mul_deg hz.deg hy.deg
      simp [shiftZ_pair, pairZ_apply, l, cf_other B w hne hm]

theorem dyn_lie (ha : a ∈ liePart F V d) : dyn B d a = d • a := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add y z _ _ h k => simp [h, k, smul_add]
  | smul r y _ h => simp [h]
  | mem y hy =>
    change LieTerm d y at hy
    change splitZ y (proj B d) = _
    have he := hy.split_mul (x := 1) (n := 0) (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
    rw [mul_one, show splitZ (1 : (TensorAlgebra F V)) = 0 by simp [splitZ, stateZ]] at he
    simp [he, pairZ_apply, shiftZ_apply, proj_deg B hy.deg]

variable [CharZero F]

def projector (n : ℕ) : Module.End F (TensorAlgebra F V) := (n : F)⁻¹ • dyn B n

theorem projector_lie (hd : 0 < d) (ha : a ∈ liePart F V d) : projector B d a = a := by
  rw [projector, LinearMap.smul_apply, dyn_lie B ha, ← Nat.cast_smul_eq_nsmul F,
    inv_smul_smul₀ (by exact_mod_cast hd.ne')]

open Finset

def rejoin (d : ℕ) (f : Module.End F (TensorAlgebra F V)) (z : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) : (TensorAlgebra F V) :=
  ∑ w : Word b d, f (mon B w) * z ((cf B w).smulRight 1)

omit [CharZero F] in
theorem rejoin_pair (f : Module.End F (TensorAlgebra F V)) (a x : (TensorAlgebra F V)) :
    rejoin B d f (pairZ a x) = f (proj B d a) * x := by
  simp [rejoin, proj_apply, map_sum, Finset.sum_mul, pairZ_apply]

theorem rejoin_all (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) :
    ∑ d ∈ Icc 1 n, rejoin B d (projector B d) (splitZ x) = n • x := by
  rw [← splitZ_degree hx]
  have hp := splitZ_pairs hx
  generalize splitZ x = z at *
  induction hp with
  | zero => simp [rejoin]
  | add _ _ h k =>
    have hsum (d : ℕ) (f : Module.End F (TensorAlgebra F V)) (y z : (Module.End F (TensorAlgebra F V) →ₗ[F] TensorAlgebra F V)) :
        rejoin B d f (y+z) = rejoin B d f y + rejoin B d f z := by
      simp [rejoin, mul_add, sum_add_distrib]
    simp only [hsum, sum_add_distrib, h, k, LinearMap.add_apply]
  | @pair e k a y ha hy he =>
    rw [sum_eq_single_of_mem e (mem_Icc.mpr ⟨ha.pos, by omega⟩)]
    · rw [rejoin_pair, proj_deg B ha.deg, projector_lie B ha.pos (Submodule.subset_span ha),
        pairZ_apply, LinearMap.id_apply]
    · intro j _ h
      rw [rejoin_pair, proj_other B h ha.deg, map_zero, zero_mul]

variable (g : TensorAlgebra F V →ₐ[F] TensorAlgebra F V)

def Keeps (g : (TensorAlgebra F V) →ₐ[F] (TensorAlgebra F V)) := ∀ ⦃v : V⦄, ∃ w : V, g ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) v) = (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) w

omit [CharZero F] in
theorem Keeps.deg (hg : Keeps g) : Gr n n g.toLinearMap := by
  intro y hy
  change g y ∈ _
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, pow_zero]
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩
  | add y z i _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | mem_mul _ hm i x _ h =>
    obtain ⟨v, rfl⟩ := hm
    obtain ⟨w, hw⟩ := hg (v := v)
    rw [map_mul, hw, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) h

omit [CharZero F] in
theorem Keeps.lie (hg : Keeps g) (ha : a ∈ liePart F V d) : g a ∈ liePart F V d := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem a ha =>
    apply Submodule.subset_span
    change LieTerm d (g a)
    change LieTerm d a at ha
    induction ha with
    | gen v =>
      obtain ⟨w, hw⟩ := hg (v := v)
      rw [hw]
      exact .gen _
    | ad v _ ih =>
      obtain ⟨w, hw⟩ := hg (v := v)
      rw [comm_apply, map_sub, map_mul, map_mul, hw]
      exact .ad _ ih

/-- Trace contribution of selections of length d in degree n, with f applied
to the bracket before multiplying the factors. Moving the left multiplication
around the trace reduces n by d in `mass_step`. -/
def mass (n d : ℕ) (f : Module.End F (TensorAlgebra F V)) : F :=
  ∑ w : Word b d, tr B n ((LinearMap.mulLeft F (f (mon B w))).comp
    ((extract B w).comp g.toLinearMap))

theorem mass_sum (hg : Keeps g) (n : ℕ) :
    ∑ d ∈ Icc 1 n, mass B g n d (projector B d) = n • tr B n g.toLinearMap := by
  simp only [mass, tr, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  conv_lhs =>
    enter [2, d]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine sum_congr rfl fun w _ => ?_
  have he := congrArg (cf B w) (rejoin_all B (hg.deg g (mon_deg B w)))
  simp only [map_sum, rejoin, map_nsmul] at he
  exact he

omit [CharZero F] in
theorem mass_step (hg : Keeps g) (hd : d ≤ n) {f : Module.End F (TensorAlgebra F V)}
    (hf : ∀ y ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ d, f y ∈ liePart F V d) :
    mass B g n d f = d • tr B d (g.toLinearMap.comp f) * tr B (n-d) g.toLinearMap +
      mass B g (n-d) d (g.toLinearMap.comp f) := by
  unfold mass
  rw [tr, Finset.smul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have hy := hf _ (mon_deg B w)
  have hL : Gr (n-d) n (LinearMap.mulLeft F (f (mon B w))) := by
    intro y h
    have := mul_deg (lie_deg hy) h
    rwa [Nat.add_sub_of_le hd] at this
  have hR : Gr n (n-d) ((extract B w).comp g.toLinearMap) :=
    fun _ hx => extract_deg B w (hg.deg g hx)
  rw [tr_cycle B hR hL]
  simp only [tr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul]
  rw [extract_mul B w (x := g (mon B v)) (n := n-d) (hg.lie g hy) (hg.deg g (mon_deg B v)), map_add, map_nsmul, map_smul,
    smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]

omit [CharZero F] in
theorem mass_zero (hg : Keeps g) (hd : n < d) (f : Module.End F (TensorAlgebra F V)) : mass B g n d f = 0 := by
  have he (w : Word b d) (v : Word b n) (hg : Keeps g) : extract B w (g (mon B v)) = 0 := by
    have hp := splitZ_pairs (hg.deg g (mon_deg B v))
    change splitZ (g.toLinearMap (mon B v)) _ = 0
    generalize splitZ (g.toLinearMap (mon B v)) = z at hp ⊢
    induction hp with
    | zero => rfl
    | add _ _ h k => simp [h, k]
    | @pair e k a x ha hx h => simp [pairZ_apply, cf_other B w (show d ≠ e by omega) ha.deg]
  simp [mass, tr, fun w v => he w v hg]

omit [CharZero F] in
/-- Subtracting t times the previous degree cancels every contribution with
a nonempty remaining word. The surviving term occurs exactly when d divides n. -/
theorem mass_diff (hg : Keeps g) (t : F) (ht : ∀ k, tr B k g.toLinearMap = t ^ k)
    (hd : 0 < d) (hn : 0 < n) {f : Module.End F (TensorAlgebra F V)}
    (hf : ∀ y ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ d, f y ∈ liePart F V d) :
    mass B g n d f - mass B g (n-1) d f * t =
    if d ∣ n then d • tr B d ((g.toLinearMap ^ (n/d)).comp f) else 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    rcases lt_trichotomy n d with h | h | h
    · rw [mass_zero B g hg h, mass_zero B g hg (show n-1 < d by omega),
        ite_eq_right (Nat.not_dvd_of_pos_of_lt hn h), zero_mul, sub_zero]
    · subst n
      rw [mass_step B g hg le_rfl hf, mass_zero B g hg (show d-1 < d by omega),
        Nat.sub_self, mass_zero B g hg hd, ht, pow_zero, mul_one, add_zero, zero_mul,
        sub_zero, ite_eq_left (dvd_refl d), Nat.div_self hd, pow_one]
    rw [mass_step B g hg h.le hf, mass_step B g hg (show d ≤ n-1 by omega) hf, ht, ht,
      show n-1-d = n-d-1 by omega, show t ^ (n-d) = t ^ (n-d-1) * t by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n-d by omega)]]
    have he := ih (n-d) (by omega) (by omega) (f := g.toLinearMap.comp f)
      (fun y hy => hg.lie g (hf y hy))
    simp only [Nat.dvd_sub_iff_left h.le (dvd_refl d)] at he
    have heq : n/d = (n-d)/d + 1 := by
      rw [← Nat.add_div_right _ hd, Nat.sub_add_cancel h.le]
    rw [heq, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [← he]
    ring

theorem divisor_trace (hg : Keeps g) (t : F) (ht : ∀ k, tr B k g.toLinearMap = t ^ k)
    (hn : 0 < n) :
    ∑ d ∈ n.divisors, d • tr B d ((g.toLinearMap ^ (n/d)).comp (projector B d)) = t ^ n := by
  have hs : (Icc 1 n).filter (· ∣ n) = n.divisors := by
    ext i
    rw [mem_filter, mem_Icc]
    exact ⟨fun h => Nat.mem_divisors.mpr ⟨h.2, hn.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_mem_divisors h, Nat.divisor_le h⟩, (Nat.mem_divisors.mp h).1⟩⟩
  have hp : ∑ d ∈ Icc 1 n, mass B g (n-1) d (projector B d) =
      (n-1) • tr B (n-1) g.toLinearMap := by
    rw [← mass_sum B g hg]
    exact (sum_subset (Icc_subset_Icc_right (show n-1 ≤ n by omega)) (by
      intro d hd' hd
      exact mass_zero B g hg (by simp at hd hd'; omega) _)).symm
  rw [← hs, sum_filter]
  refine (sum_congr rfl (g := fun d => mass B g n d (projector B d) -
    mass B g (n-1) d (projector B d) * t) fun d hd =>
    (mass_diff B g hg t ht (mem_Icc.mp hd).1 hn (fun y hy =>
      Submodule.smul_mem _ _ (dyn_mem B hy))).symm).trans ?_
  rw [sum_sub_distrib, ← Finset.sum_mul, mass_sum B g hg, hp, ht, ht, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hn]
  ring

/-- Invert on the divisors of n. In degree m the relevant action is the
(n/m)-th power, so that passing from m to a divisor d gives the (n/d)-th power. -/
theorem witt_trace (hn : 0 < n) (h : ℕ → F)
    (hp : ∀ i : ℕ, ∃ u : (TensorAlgebra F V) →ₐ[F] (TensorAlgebra F V), Keeps u ∧ u.toLinearMap = g.toLinearMap ^ i ∧
      ∀ k, tr B k u.toLinearMap = h i ^ k) :
    (n : F) * tr B n (g.toLinearMap.comp (projector B n)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : F) * h d ^ (n/d) := by
  let f := fun d => d • tr B d ((g.toLinearMap ^ (n/d)).comp (projector B d))
  let r := fun m => h (n/m) ^ m
  have hsum : ∀ m > 0, m ∈ {k | k ∣ n} → ∑ d ∈ m.divisors, f d = r m := by
    intro m hm hmn
    change m ∣ n at hmn
    obtain ⟨u, hu, he, ht⟩ := hp (n/m)
    refine Eq.trans ?_ (divisor_trace B u hu (h (n/m)) ht hm)
    refine sum_congr rfl fun d hd => ?_
    have hdm := (Nat.mem_divisors.mp hd).1
    have hd' : n / d = (n / m) * (m / d) := by
      rw [← Nat.mul_div_assoc _ hdm, Nat.div_mul_cancel hmn]
    unfold f
    rw [he, ← pow_mul, hd']
  have hw := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := r)
    {k | k ∣ n} (fun _ _ hd hmn => dvd_trans hd hmn)).mp hsum n hn (dvd_refl n)
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (ArithmeticFunction.moebius i : F) * r j)] at hw
  simp only [f, Nat.div_self hn, pow_one, nsmul_eq_mul] at hw
  rw [← hw]
  exact sum_congr rfl fun d hd => by
    simp only [r, Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn.ne']


def act (M : Matrix (Fin b) (Fin b) F) : (TensorAlgebra F V) →ₐ[F] (TensorAlgebra F V) :=
  TensorAlgebra.lift F (((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)).comp (Matrix.toLin B B M))

omit [CharZero F] in
theorem act_keeps (M : Matrix (Fin b) (Fin b) F) : Keeps (act B M) :=
  fun {_} => ⟨_, TensorAlgebra.lift_ι_apply _ _⟩

omit [CharZero F] in
theorem act_pow (M : Matrix (Fin b) (Fin b) F) (i : ℕ) :
    (act B (M ^ i)).toLinearMap = (act B M).toLinearMap ^ i := by
  induction i with
  | zero =>
    have he : act B (M ^ 0) = AlgHom.id F (TensorAlgebra F V) := by
      ext v
      simp [act]
    rw [he, pow_zero]
    rfl
  | succ i ih =>
    have he : act B (M ^ (i+1)) = (act B (M ^ i)).comp (act B M) := by
      ext v
      simp only [act, AlgHom.toLinearMap_apply, TensorAlgebra.lift_ι_apply, AlgHom.comp_apply, LinearMap.comp_apply,
        pow_succ, Matrix.toLin_mul B B B]
    rw [he, pow_succ, ← ih]
    rfl

omit [CharZero F] in
theorem act_mon (M : Matrix (Fin b) (Fin b) F) (w : Word b n) :
    act B M (mon B w) = ∑ v, tensorMat n M v w • mon B v := by
  induction n with
  | zero => simp [mon_zero, tensorMat, Word]
  | succ n ih =>
    rw [mon_cons, map_mul, show act B M ((TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) (B (w 0))) =
        (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V) (∑ j, M j (w 0) • B j) by simp [act, Matrix.toLin_self],
      ih, map_sum, Finset.sum_mul, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Fin b),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mon_cons]
    simp [tensorMat, Fin.prod_univ_succ, smul_smul, mul_comm]

omit [CharZero F] in
theorem act_trace (M : Matrix (Fin b) (Fin b) F) (n : ℕ) :
    tr B n (act B M).toLinearMap = M.trace ^ n := by
  rw [← tensorMat_trace]
  unfold tr
  refine sum_congr rfl fun w _ => ?_
  simp [act_mon, cf_mon, Matrix.diag_apply]

def readW (n : ℕ) : (TensorAlgebra F V) →ₗ[F] (Word b n → F) := LinearMap.pi (cf B)

def writeW (n : ℕ) : (Word b n → F) →ₗ[F] (TensorAlgebra F V) :=
  ∑ w, (LinearMap.proj w).smulRight (mon B w)

omit [CharZero F] in
theorem write_apply (v : Word b n → F) :
    writeW B n v = ∑ w, v w • mon B w := by simp [writeW, LinearMap.sum_apply]

omit [CharZero F] in
theorem read_apply (y : (TensorAlgebra F V)) (w : Word b n) : readW B n y w = cf B w y := rfl

omit [CharZero F] in
theorem write_deg (v : Word b n → F) : writeW B n v ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n := by
  rw [write_apply]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (mon_deg B w)

omit [CharZero F] in
theorem read_write (v : Word b n → F) : readW B n (writeW B n v) = v := by
  funext w
  simp [read_apply, write_apply, cf_mon]

omit [CharZero F] in
theorem write_read (hx : x ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n) : writeW B n (readW B n x) = x := by
  rw [write_apply]
  exact (proj_apply B n x).symm.trans (proj_deg B hx)

omit [CharZero F] in
theorem act_write (M : Matrix (Fin b) (Fin b) F) (v : Word b n → F) :
    act B M (writeW B n v) = writeW B n ((tensorMat n M).mulVec v) := by
  simp only [write_apply, map_sum, map_smul, act_mon, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun s _ => by rw [mul_comm]

def lieW (n : ℕ) : Submodule F (Word b n → F) :=
  (liePart F V n).comap (writeW B n)

omit [CharZero F] in
theorem tensor_lieW (M : Matrix (Fin b) (Fin b) F) {v : Word b n → F} (hv : v ∈ lieW B n) :
    (tensorMat n M).mulVec v ∈ lieW B n := by
  change writeW B n _ ∈ liePart F V n
  rw [← act_write]
  exact (act_keeps B M).lie _ hv

def projW (n : ℕ) : (Word b n → F) →ₗ[F] lieW B n :=
  ((readW B n).comp ((projector B n).comp (writeW B n))).codRestrict _ fun v => by
    have h : projector B n (writeW B n v) ∈ liePart F V n :=
      Submodule.smul_mem _ _ (dyn_mem B (write_deg B v))
    change writeW B n (readW B n (projector B n (writeW B n v))) ∈ liePart F V n
    rw [write_read B (lie_deg h)]
    exact h

theorem projW_id (hn : 0 < n) (x : lieW B n) : projW B n x.val = x := by
  apply Subtype.ext
  change readW B n (projector B n (writeW B n x.val)) = _
  rw [projector_lie B hn x.property, read_write]

theorem restricted_trace (hn : 0 < n) (M : Matrix (Fin b) (Fin b) F)
    (L : Module.End F (lieW B n)) (hL : ∀ v, (L v).val = (tensorMat n M).mulVec v.val) :
    LinearMap.trace F _ L = tr B n ((act B M).toLinearMap.comp (projector B n)) := by
  let j := (lieW B n).subtype.comp L
  have he : (projW B n).comp j = L := LinearMap.ext fun x => projW_id B hn (L x)
  rw [← he, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace F (Pi.basisFun F _),
    LinearMap.toMatrix_eq_toMatrix']
  refine sum_congr rfl fun w _ => ?_
  change LinearMap.toMatrix' _ w w = _
  rw [LinearMap.toMatrix'_apply]
  change (L (projW B n (Pi.single w 1))).val w = _
  rw [hL]
  have hm : writeW B n (Pi.single w 1) = mon B w := by
    simp [write_apply, Pi.single_apply, ite_smul]
  have hp : projector B n (mon B w) ∈ (LinearMap.range (TensorAlgebra.ι F : V →ₗ[F] TensorAlgebra F V)) ^ n :=
    lie_deg (Submodule.smul_mem _ _ (dyn_mem B (mon_deg B w)))
  have hx := act_write B M (readW B n (projector B n (mon B w)))
  rw [write_read B hp] at hx
  change (tensorMat n M *ᵥ readW B n (projector B n (writeW B n (Pi.single w 1)))) w =
    cf B w (act B M (projector B n (mon B w)))
  rw [hm, hx, ← read_apply, read_write]

end Dynkin

section ComplexLie

variable (B : Module.Basis (Fin b) ℂ (Fin b → ℂ))

def lieAction (n : ℕ) : SU b →* (lieW B n →L[ℂ] lieW B n) where
  toFun g := (tensorAction b n g).restrict (fun _ h => tensor_lieW B g.val h)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_one (tensorAction b n)) x.val)
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_mul (tensorAction b n) g h) x.val)

theorem lie_cont (n : ℕ) : Continuous (lieAction B n) := by
  apply continuous_clm_apply.mpr
  intro x
  exact (continuous_clm_apply.mp (tensorAction_continuous b n) x.val).subtype_mk _

theorem lie_character {n : ℕ} (hn : 0 < n) (g : SU b) :
    (n : ℂ) * character (lieAction B n) g = wittSum n g := by
  unfold character
  rw [restricted_trace B hn g.val _ (fun v => rfl)]
  exact witt_trace B (act B g.val) hn (fun d => (g.val ^ d).trace)
    fun i => ⟨_, act_keeps B (g.val ^ i), act_pow B g.val i, act_trace B _⟩

end ComplexLie

section Transfer

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

/-- Compare ranks by normalizing a nonzero coordinate and inducting on the
two coordinate kernels. Only preservation of the values zero and one is needed. -/
theorem rank_transfer {ι U V : Type} [AddCommGroup V] [Module E V] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [FiniteDimensional E V] (f : U →ₗ[ℂ] (ι → ℂ)) (g : V →ₗ[E] (ι → E))
    (hf : Function.Injective f)
    (hl : ∀ x : U, ∃ y : V, ∀ i, (f x i = 0 → g y i = 0) ∧ (f x i = 1 → g y i = 1)) :
    Module.finrank ℂ U ≤ Module.finrank E V := by
  by_cases h : Module.finrank ℂ U = 0
  · omega
  have hn : Nontrivial U := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show f x ≠ 0 from by rw [← map_zero f]; exact hf.ne hx)
  change f x i ≠ 0 at hi
  let a := (LinearMap.proj i).comp f
  let c := (LinearMap.proj i).comp g
  obtain ⟨y, hy⟩ := hl ((f x i)⁻¹ • x)
  have hey : c y = 1 := (hy i).2 (by simp [hi])
  have h₁ := a.finrank_range_add_finrank_ker
  have h₂ := c.finrank_range_add_finrank_ker
  have ha' : Function.Surjective a := by
    intro z
    exact ⟨(z / f x i) • x, by rw [map_smul]; exact div_mul_cancel₀ z hi⟩
  have hc' : Function.Surjective c := fun z => ⟨z • y, by simp [hey]⟩
  rw [LinearMap.range_eq_top.mpr ha', finrank_top, Module.finrank_self] at h₁
  rw [LinearMap.range_eq_top.mpr hc', finrank_top, Module.finrank_self] at h₂
  have hlt : Module.finrank ℂ a.ker < Module.finrank ℂ U := by omega
  have hr := rank_transfer (f.comp a.ker.subtype) (g.comp c.ker.subtype)
    (hf.comp a.ker.subtype_injective) (fun v => by
      obtain ⟨w, hw⟩ := hl v.val
      exact ⟨⟨w, (hw i).1 v.property⟩, hw⟩)
  omega
termination_by Module.finrank ℂ U

theorem exists_coeff_map (E : Type) [Field E] [CharZero E] :
    ∃ φ : ℂ →ₗ[ℚ] E, φ 1 = 1 := by
  let l := LinearMap.toSpanSingleton ℚ ℂ (1 : ℂ)
  have hi : Function.Injective l := by
    intro x y h
    simpa [l, Algebra.smul_def] using h
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective l (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(Algebra.linearMap ℚ E).comp r, ?_⟩
  have he : r 1 = 1 := by simpa [l] using DFunLike.congr_fun hr (1 : ℚ)
  simp [he]

variable (C : Module.Basis (Fin b) ℂ (Fin b → ℂ)) (B : Module.Basis (Fin b) E V)


def transport (φ : ℂ →+ E) : (TensorAlgebra ℂ (Fin b → ℂ)) →+ (TensorAlgebra E V) where
  toFun x := (wordsEquiv B).symm (MonoidAlgebra.map φ (wordsEquiv C x))
  map_zero' := by simp
  map_add' := by intros; simp [MonoidAlgebra.map_add]

theorem transport_smul (φ : ℂ →+ E) (r : ℂ) (x : (TensorAlgebra ℂ (Fin b → ℂ))) :
    transport C B φ (r • x) = transport C B (φ.comp (AddMonoidHom.mulLeft r)) x := by
  apply (wordsEquiv B).injective
  simp [transport]
  ext m
  simp

theorem eq_gen {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (D : Module.Basis (Fin b) K W) (i : Fin b) :
    wordsEquiv D (TensorAlgebra.ι K (D i)) =
      MonoidAlgebra.single (FreeMonoid.of i) 1 := by
  simp [wordsEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem transport_gen (φ : ℂ →+ E) (i : Fin b) :
    transport C B φ (TensorAlgebra.ι ℂ (C i)) = φ 1 • TensorAlgebra.ι E (B i) := by
  apply (wordsEquiv B).injective
  simp [transport, eq_gen, MonoidAlgebra.map_single, MonoidAlgebra.smul_single]

theorem transport_comm (φ : ℂ →+ E) (i : Fin b) (x : (TensorAlgebra ℂ (Fin b → ℂ))) :
    transport C B φ (comm (TensorAlgebra.ι ℂ (C i)) x) =
      comm (TensorAlgebra.ι E (B i)) (transport C B φ x) := by
  apply (wordsEquiv B).injective
  rw [comm_apply, comm_apply, map_sub, map_sub, map_sub]
  simp [transport, eq_gen]
  generalize wordsEquiv C x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | single m r => simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.map_single]
  | add y z h k =>
    simp only [mul_add, add_mul, MonoidAlgebra.map_add]
    rw [add_sub_add_comm, h, k, add_sub_add_comm]

theorem lie_comm {d : ℕ} (i : Fin b) {x : (TensorAlgebra E V)} (hx : x ∈ liePart E V d) :
    comm (TensorAlgebra.ι E (B i)) x ∈ liePart E V (d+1) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem _ h => exact Submodule.subset_span (LieTerm.ad _ h)

theorem transport_lie {d : ℕ} {x : (TensorAlgebra ℂ (Fin b → ℂ))} (hx : x ∈ liePart ℂ (Fin b → ℂ) d)
    (φ : ℂ →+ E) : transport C B φ x ∈ liePart E V d := by
  induction hx using Submodule.span_induction generalizing φ with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ (h φ) (k φ)
  | smul r _ _ h => rw [transport_smul]; exact h _
  | mem x h =>
    change LieTerm d x at h
    induction h generalizing φ with
    | gen v =>
      rw [← C.sum_repr v, map_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, transport_smul, transport_gen]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.gen _))
    | @ad d a v ha ih =>
      have he : comm (TensorAlgebra.ι ℂ v) a =
          ∑ i, C.repr v i • comm (TensorAlgebra.ι ℂ (C i)) a := by
        conv_lhs => rw [← C.sum_repr v]
        simp [-Module.Basis.sum_repr, comm_apply, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib]
      rw [he, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [transport_smul, transport_comm]
      exact lie_comm B i (ih _)

theorem transfer_lieW {n : ℕ} {x : Word b n → ℂ} (hx : x ∈ lieW C n) (φ : ℂ →+ E) :
    (fun w => φ (x w)) ∈ lieW B n := by
  change writeW B n _ ∈ liePart E V n
  have he : writeW B n (fun w => φ (x w)) = transport C B φ (writeW C n x) := by
    rw [write_apply, write_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    apply (wordsEquiv B).injective
    simp [mon, transport, MonoidAlgebra.smul_single, MonoidAlgebra.map_single]
  rw [he]
  exact transport_lie C B hx φ

end Transfer

section Unitary

variable {F : Type} [Field F] {q : ℕ}

def Fix (x : Word b q → F) (M : Matrix (Fin b) (Fin b) F) : Prop :=
  (tensorMat q M).mulVec x = x

theorem Fix.mul {x : Word b q → F} {M N : Matrix (Fin b) (Fin b) F}
    (hM : Fix x M) (hN : Fix x N) : Fix x (M*N) := by
  unfold Fix at *
  rw [tensorMat_mul, ← Matrix.mulVec_mulVec, hN, hM]

def freq (w : Word b q) (i : Fin b) := (Finset.univ.filter (fun k => w k = i)).card

theorem fix_diag (D : Fin b → F) (x : Word b q → F) :
    Fix x (Matrix.diagonal D) ↔ ∀ w, x w ≠ 0 → ∏ i, D i ^ freq w i = 1 := by
  have he (w : Word b q) :
      ((tensorMat q (Matrix.diagonal D)).mulVec x) w =
      (∏ i, D i ^ freq w i) * x w := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single w]
    · simp only [tensorMat, Matrix.of_apply, Matrix.diagonal_apply_eq]
      rw [← Finset.prod_fiberwise Finset.univ w (fun k => D (w k))]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold freq
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun k hk => congrArg D (Finset.mem_filter.mp hk).2
    · intro v _ hv
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (Ne.symm hv)
      change (∏ k, Matrix.diagonal D (w k) (v k)) * x v = 0
      rw [Finset.prod_eq_zero (f := fun k => Matrix.diagonal D (w k) (v k))
        (Finset.mem_univ k) (Matrix.diagonal_apply_ne D hk), zero_mul]
    · simp
  unfold Fix
  rw [funext_iff]
  simp_rw [he]
  refine forall_congr' fun w => ⟨fun h hn => mul_right_cancel₀ hn (h.trans (one_mul _).symm),
    fun h => ?_⟩
  by_cases hn : x w = 0
  · simp [hn]
  rw [h hn, one_mul]

def twoDiag (i j : Fin b) (z : F) (k : Fin b) : F :=
  (if k = i then z else 1) * (if k = j then z⁻¹ else 1)

theorem twoDiag_det (i j : Fin b) {z : F} (hz : z ≠ 0) :
    (Matrix.diagonal (twoDiag i j z)).det = 1 := by
  simp only [Matrix.det_diagonal, twoDiag, Finset.prod_mul_distrib]
  simp [hz]

theorem twoDiag_su (i j : Fin b) {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.diagonal (twoDiag i j z) ∈ SU b := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, twoDiag_det i j hn⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have he (k : Fin b) : ‖twoDiag i j z k‖ = 1 := by
    unfold twoDiag
    split_ifs <;> simp [hz]
  ext k l
  by_cases h : k = l
  · subst l
    simp [Complex.conj_mul', he]
  · simp [h]

theorem equal_counts {r s : ℕ} (h : ∀ z : ℂ, ‖z‖ = 1 → z ^ r = z ^ s) : r = s := by
  by_contra hne
  have hdiff : (r : ℂ) - s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  let t : ℝ := Real.pi / ((r : ℝ) - s)
  have he := h _ (Complex.norm_exp_ofReal_mul_I t)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← div_eq_one_iff_eq
    (Complex.exp_ne_zero _), ← Complex.exp_sub, ← sub_mul] at he
  have ht : ((r : ℂ) - s) * ((t : ℂ) * Complex.I) = Real.pi * Complex.I := by
    unfold t
    push_cast
    field_simp
  rw [ht, Complex.exp_pi_mul_I] at he
  norm_num at he

theorem balanced {x : Word b q → ℂ} (h : ∀ g : SU b, Fix x g.val)
    (w : Word b q) (hw : x w ≠ 0) (i j : Fin b) : freq w i = freq w j := by
  apply equal_counts
  intro z hz
  have he := (fix_diag _ _).mp (h ⟨_, twoDiag_su i j hz⟩) w hw
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  simp only [twoDiag, mul_pow, Finset.prod_mul_distrib, ite_pow, one_pow, inv_pow] at he
  simpa [← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero _ hz')] using he

theorem diag_transfer {x : Word b q → ℂ} (h : ∀ g : SU b, Fix x g.val)
    (φ : ℂ →+ F) (D : Fin b → F) (hD : (Matrix.diagonal D).det = 1) :
    Fix (fun w => φ (x w)) (Matrix.diagonal D) := by
  rw [Matrix.det_diagonal] at hD
  rw [fix_diag]
  intro w hw
  have hw' : x w ≠ 0 := fun e => hw (by rw [e, map_zero])
  cases isEmpty_or_nonempty (Fin b) with
  | inl => simp
  | inr hh =>
    obtain ⟨i⟩ := hh
    simp_rw [fun j => balanced h w hw' j i]
    rw [Finset.prod_pow, hD, one_pow]

variable {i j : Fin b}

def rot (i j : Fin b) (a c : ℂ) :=
  Matrix.transvection i j a * Matrix.transvection j i c * Matrix.transvection i j a

theorem rot_rows (h : i ≠ j) (a c : ℂ) (M : Matrix (Fin b) (Fin b) ℂ) (l : Fin b) :
    (rot i j a c * M) i l = (1 + a*c) * M i l + (2*a + a*a*c) * M j l ∧
    (rot i j a c * M) j l = c * M i l + (1 + a*c) * M j l := by
  simp only [rot, Matrix.mul_assoc, Matrix.transvection_mul_apply_same,
    Matrix.transvection_mul_apply_of_ne _ _ i _ h, Matrix.transvection_mul_apply_of_ne _ _ j _ h.symm]
  constructor <;> ring

theorem rot_other (a c : ℂ) (M : Matrix (Fin b) (Fin b) ℂ) (k l : Fin b)
    (hi : k ≠ i) (hj : k ≠ j) : (rot i j a c * M) k l = M k l := by
  simp only [rot, Matrix.mul_assoc, Matrix.transvection_mul_apply_of_ne _ _ k _ hi,
    Matrix.transvection_mul_apply_of_ne _ _ k _ hj]

theorem rot_su (h : i ≠ j) (a c : ℂ) (ha : star a = a) (hc : star c = c)
    (hs : 2*a + a*a*c = -c) : rot i j a c ∈ SU b := by
  have he (k l : Fin b) (z : ℂ) (hz : star z = z) :
      star (Matrix.transvection k l z) = Matrix.transvection l k z := by
    ext r s
    change (starRingEnd ℂ) z = z at hz
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, hz, and_comm,
      eq_comm, apply_ite (starRingEnd ℂ)]
  have ht : star (rot i j a c) = rot j i a c := by
    simp only [rot, star_mul, he _ _ a ha, he _ _ c hc, Matrix.mul_assoc]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff', ht]
  refine ⟨?_, by simp [rot, Matrix.det_transvection_of_ne _ _ h,
    Matrix.det_transvection_of_ne _ _ h.symm]⟩
  have hp : (1+a*c)^2 + c^2 = 1 := by
    linear_combination c * hs
  ext k l
  have hr := rot_rows h a c 1 l
  rw [Matrix.mul_one, hs] at hr
  by_cases hi : k = i
  · subst k
    rw [(rot_rows h.symm a c _ l).2, hr.1, hr.2]
    linear_combination (1 : Matrix (Fin b) (Fin b) ℂ) i l * hp
  by_cases hj : k = j
  · subst k
    rw [(rot_rows h.symm a c _ l).1, hs, hr.1, hr.2]
    linear_combination (1 : Matrix (Fin b) (Fin b) ℂ) j l * hp
  rw [rot_other _ _ _ k l hj hi]
  simpa using rot_other a c 1 k l hi hj

/-- Two rational plane rotations and a determinant-one diagonal give a
nontrivial rational shear. Its parameter can then be scaled by any nonzero
square by diagonal conjugation in the target field. -/
theorem shear (h : i ≠ j) : rot i j (-1/3) (3/5) *
    Matrix.diagonal (twoDiag i j (4/3 : ℂ)) * rot i j (1/2) (-4/5) =
    Matrix.transvection i j (7/12 : ℂ) := by
  rw [Matrix.mul_assoc]
  ext k l
  have hr := rot_rows h (1/2) (-4/5) 1 l
  rw [Matrix.mul_one] at hr
  conv_rhs => rw [← Matrix.mul_one (Matrix.transvection _ _ _)]
  by_cases hi : k = i
  · subst k
    rw [(rot_rows h _ _ _ _).1, Matrix.diagonal_mul, Matrix.diagonal_mul, hr.1, hr.2,
      Matrix.transvection_mul_apply_same]
    simp [twoDiag, h, Ne.symm h]
    ring
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
  by_cases hj : k = j
  · subst k
    rw [(rot_rows h _ _ _ _).2, Matrix.diagonal_mul, Matrix.diagonal_mul, hr.1, hr.2]
    simp [twoDiag, h, Ne.symm h]
    ring
  rw [rot_other _ _ _ k l hi hj, Matrix.diagonal_mul]
  simpa [twoDiag, hi, hj] using rot_other (1/2) (-4/5) 1 k l hi hj

theorem shear_fixed (hij : i ≠ j) {x : Word b q → ℂ}
    (h : ∀ g : SU b, Fix x g.val) : Fix x (Matrix.transvection i j (7/12 : ℂ)) := by
  have hd := diag_transfer h (AddMonoidHom.id ℂ) _
    (twoDiag_det i j (show (4/3 : ℂ) ≠ 0 by norm_num))
  rw [← shear hij]
  exact ((h ⟨_, rot_su hij (-1/3) (3/5) (by simp) (by simp) (by norm_num)⟩).mul hd).mul
    (h ⟨_, rot_su hij (1/2) (-4/5) (by simp) (by simp) (by norm_num)⟩)

variable [CharZero F]

theorem rational_transfer {x : Word b q → ℂ} (φ : ℂ →ₗ[ℚ] F)
    (M : Matrix (Fin b) (Fin b) ℚ) (h : Fix x (M.map (Rat.castHom ℂ))) :
    Fix (fun w => φ (x w)) (M.map (Rat.castHom F)) := by
  have he {K : Type} [Field K] [CharZero K] (w v : Word b q) :
      tensorMat q (M.map (Rat.castHom K)) w v = (tensorMat q M w v : ℚ) := by
    simp [tensorMat]
  unfold Fix at *
  funext w
  have hw := congrArg φ (congrFun h w)
  simp only [Matrix.mulVec, dotProduct, he, map_sum] at hw ⊢
  have ht (r : ℚ) (z : ℂ) : φ ((r : ℂ) * z) = (r : F) * φ z := by
    rw [← smul_eq_mul, Rat.cast_smul_eq_qsmul, map_smul, ← Rat.cast_smul_eq_qsmul F, smul_eq_mul]
  simpa only [ht] using hw

theorem shear_transfer (hij : i ≠ j) {x : Word b q → ℂ}
    (h : ∀ g : SU b, Fix x g.val) (φ : ℂ →ₗ[ℚ] F) :
    Fix (fun w => φ (x w)) (Matrix.transvection i j (7/12 : F)) := by
  have he (K : Type) [Field K] [CharZero K] :
      (Matrix.transvection i j (7/12 : ℚ)).map (Rat.castHom K) =
      Matrix.transvection i j (7/12 : K) := by
    ext r s
    simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num
  rw [← he F]
  exact rational_transfer φ _ (by rw [he ℂ]; exact shear_fixed hij h)

variable [IsAlgClosed F]

theorem trans_transfer (hij : i ≠ j) {x : Word b q → ℂ}
    (h : ∀ g : SU b, Fix x g.val) (φ : ℂ →ₗ[ℚ] F) (t : F) :
    Fix (fun w => φ (x w)) (Matrix.transvection i j t) := by
  by_cases ht : t = 0
  · simp [Fix, ht, tensorMat_one]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t / (7/12 : F)) (show 0 < 2 by decide)
  have hn : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hz
    exact (div_ne_zero ht (by norm_num)) hz.symm
  let D := Matrix.diagonal (twoDiag i j z)
  have he : D * Matrix.transvection i j (7/12 : F) = Matrix.transvection i j t * D := by
    ext k l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases heq : k = l
    · subst l
      exact mul_comm _ _ |>.trans (by
        simp [Matrix.transvection, Matrix.single_apply]
        grind)
    by_cases hk : i = k
    · subst k
      by_cases hl : j = l
      · subst l
        simp [Matrix.transvection, twoDiag, hij, Ne.symm hij]
        field_simp at hz ⊢
        linear_combination hz
      · simp [Matrix.transvection, heq, hl]
    · simp [Matrix.transvection, heq, hk]
  have hd : Fix (fun w => φ (x w)) D := diag_transfer h φ.toAddMonoidHom _ (twoDiag_det i j hn)
  have hf := hd.mul (shear_transfer hij h φ)
  rw [he] at hf
  unfold Fix at hf hd ⊢
  rwa [tensorMat_mul, ← Matrix.mulVec_mulVec, hd] at hf

theorem sl_transfer {x : Word b q → ℂ} (h : ∀ g : SU b, Fix x g.val)
    (φ : ℂ →ₗ[ℚ] F) (M : Matrix (Fin b) (Fin b) F) (hm : M.det = 1) :
    Fix (fun w => φ (x w)) M := by
  refine Matrix.diagonal_transvection_induction (Fix (fun w => φ (x w))) M ?_ ?_
    (fun _ _ ha hb => ha.mul hb)
  · exact fun D hD => diag_transfer h φ.toAddMonoidHom D (hD.trans hm)
  · exact fun r => trans_transfer r.hij h φ r.c

end Unitary

section Conclusion

variable {E V : Type} [Field E] [CharZero E] [IsAlgClosed E]
  [AddCommGroup V] [Module E V] {n : ℕ}
  (B : Module.Basis (Fin b) E V)

include B in
theorem compare_fields (S : Submodule E (TensorAlgebra E V))
    (hs : S ≤ (LinearMap.range (TensorAlgebra.ι E : V →ₗ[E] TensorAlgebra E V)) ^ n)
    (hi : ∀ x ∈ liePart E V n, (∀ g : V ≃ₗ[E] V, LinearMap.det g.toLinearMap = 1 →
      TensorAlgebra.lift E ((TensorAlgebra.ι E).comp g.toLinearMap) x = x) → x ∈ S) :
    Module.finrank ℂ (invariants (lieAction (Pi.basisFun ℂ (Fin b)) n)) ≤
      Module.finrank E S := by
  let C := Pi.basisFun ℂ (Fin b)
  let U := invariants (lieAction C n)
  let f := (lieW C n).subtype.comp U.subtype
  let r := (readW B n).comp S.subtype
  have hr : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    rw [← write_read B (hs x.property), ← write_read B (hs y.property)]
    exact congrArg (writeW B n) h
  let : FiniteDimensional E S := Module.Finite.of_injective r hr
  refine rank_transfer f r ((lieW C n).subtype_injective.comp U.subtype_injective) ?_
  intro x
  obtain ⟨φ, hφ⟩ := exists_coeff_map E
  let z := fun w => φ (f x w)
  have hf : ∀ g : SU b, Fix (f x) g.val := fun g =>
    congrArg Subtype.val (show lieAction C n g x.val = x.val from x.property g)
  have hz : writeW B n z ∈ S := by
    apply hi
    · exact transfer_lieW C B x.val.property φ.toAddMonoidHom
    intro g hg
    let M := LinearMap.toMatrix B B g.toLinearMap
    have hm : M.det = 1 := (LinearMap.det_toMatrix B g.toLinearMap).trans hg
    have hfix : (tensorMat n M).mulVec z = z := sl_transfer hf φ M hm
    have he : act B M = TensorAlgebra.lift E ((TensorAlgebra.ι E).comp g.toLinearMap) := by
      rw [act, show Matrix.toLin B B M = g.toLinearMap by simp [M]]
    rw [← he, act_write, hfix]
  refine ⟨⟨_, hz⟩, fun w => ?_⟩
  change (f x w = 0 → readW B n (writeW B n z) w = 0) ∧
    (f x w = 1 → readW B n (writeW B n z) w = 1)
  rw [read_write]
  exact ⟨fun h => by simp [z, h], fun h => by simp [z, h, hφ]⟩

end Conclusion

end Rectangle

theorem Conjectures.LanglandsBridges.InvariantLieRectangleBound : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime],
      let E := AlgebraicClosure (Padic p)
      ∀ (V : Type) [AddCommGroup V] [Module E V] [FiniteDimensional E V] (u : ℕ),
        let b := Module.finrank E V
        let q := b * u
        let inc : V →ₗ[E] TensorAlgebra E V := TensorAlgebra.ι E
        let L : Submodule E (TensorAlgebra E V) :=
          sInf {W : Submodule E (TensorAlgebra E V) |
            LinearMap.range inc ≤ W ∧
            ∀ x ∈ W, ∀ y ∈ W, x * y - y * x ∈ W}
        let fixedSpace : Submodule E (TensorAlgebra E V) :=
          Submodule.span E {x : TensorAlgebra E V |
            ∀ g : (V ≃ₗ[E] V), LinearMap.det g.toLinearMap = 1 →
              TensorAlgebra.lift E (inc.comp g.toLinearMap) x = x}
        let invLie : Submodule E (TensorAlgebra E V) :=
          (LinearMap.range inc) ^ q ⊓ L ⊓ fixedSpace
        2 ≤ b → 0 < u →
        ((Nat.factorial q : ℝ) *
            (∏ a ∈ Finset.range b, (Nat.factorial a : ℝ) / (Nat.factorial (u + a) : ℝ)) -
          (q : ℝ) * Real.sqrt ((b : ℝ) ^ q)) / (q : ℝ) ≤
          (Module.finrank E invLie : ℝ)) := by
  classical
  intro p hp E V _ _ _ u b q inc L fixedSpace invLie hb hu
  let C := Pi.basisFun ℂ (Fin b)
  have hq : 0 < q := Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) hb) hu
  refine le_trans (Rectangle.bound_of_witt hb hu (Rectangle.lieAction C q)
    (Rectangle.lie_cont C q) (Rectangle.lie_character C hq)) ?_
  apply Nat.cast_le.mpr
  refine Rectangle.compare_fields (Module.finBasis E V) invLie
    (fun _ h => h.1.1) ?_
  intro x hx hfix
  refine ⟨⟨Rectangle.lie_deg hx, ?_⟩, Submodule.subset_span hfix⟩
  apply Submodule.mem_sInf.mpr
  intro W hW
  have hle (d : ℕ) : Rectangle.liePart E V d ≤ W := by
    apply Submodule.span_le.mpr
    intro y hy
    change Rectangle.LieTerm d y at hy
    induction hy with
    | gen v => exact hW.1 (LinearMap.mem_range_self inc v)
    | ad v _ ih => exact hW.2 _ (hW.1 (LinearMap.mem_range_self inc v)) _ ih
  exact hle q hx
