import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book057Paired
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Frequency.YFubini
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F G : Test} {C D : ℝ}
theorem Covered.add (hf : Covered F C) (hg : Covered G D) :
    Covered (fun r a b => F r a b + G r a b) (C+D) := by
  refine ⟨add_nonneg hf.nn hg.nn,fun r => (hf.meas r).add (hg.meas r),fun r a b => ?_⟩
  rw [add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.le r a b) (hg.le r a b))
theorem four_add (hf : Covered F C) (hg : Covered G D) (r u v : ℝ) :
    four (fun a b => F r a b + G r a b) u v = four (F r) u v + four (G r) u v := by
  rw [four,four,four,← integral_add (hf.mode_int r u v) (hg.mode_int r u v)]
  simp only [mode,add_mul]
theorem four_row (hf : Covered F C) (hg : Covered G D) (r u v : ℝ)
    (hd : ∀ a b, HasDerivAt (fun w => F r w b) (G r a b) a) :
    ‖four (F r) u v‖ * |u| = ‖four (G r) u v‖ := by
  have he : four (F r) u v * (u*I) = -four (G r) u v := by
    rw [four,four,Measure.volume_eq_prod,integral_prod_symm _ (hf.mode_int r u v),
      integral_prod_symm _ (hg.mode_int r u v),← integral_mul_const,← integral_neg]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [mode,integral_mul_const]
    rw [mul_right_comm,parts (hf.row_int r b) (hg.row_int r b) (fun a => hd a b),neg_mul]
  simpa using congrArg norm he
theorem four_col (hf : Covered F C) (hg : Covered G D) (r u v : ℝ)
    (hd : ∀ a b, HasDerivAt (F r a) (G r a b) b) :
    ‖four (F r) u v‖ * |v| = ‖four (G r) u v‖ := by
  have he : four (F r) u v * (v*I) = -four (G r) u v := by
    rw [four,four,Measure.volume_eq_prod,integral_prod _ (hf.mode_int r u v),
      integral_prod _ (hg.mode_int r u v),← integral_mul_const,← integral_neg]
    refine integral_congr_ae (.of_forall fun a => ?_)
    have aux (f : ℝ → ℂ) (b : ℝ) : f b * wave u a * wave v b =
        f b * wave v b * wave u a := mul_right_comm _ _ _
    simp only [mode,aux,integral_mul_const]
    rw [mul_right_comm,parts (hf.col_int r a) (hg.col_int r a) (hd a),neg_mul]
  simpa using congrArg norm he
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YPowers
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def PowerCost (F : Test) (k : ℕ) (q : ℝ → ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r u v, ‖four (F r) u v‖ * |q u v|^k ≤ C * weight r
theorem Covered.base {F : Test} {C : ℝ} (h : Covered F C) (q : ℝ → ℝ → ℝ) :
    PowerCost F 0 q := by
  have hp : 0 ≤ ∫ p : Pair, Function.uncurry cover p :=
    integral_nonneg (fun p => (cover_pos _ _).le)
  refine ⟨C * (∫ p : Pair, Function.uncurry cover p),mul_nonneg h.nn hp,fun r u v => ?_⟩
  rw [pow_zero,mul_one,mul_right_comm,four,← integral_const_mul]
  apply norm_integral_le_of_norm_le (cover_integrable.const_mul _)
  exact .of_forall fun p => by rw [mode_norm];exact h.le _ _ _
theorem power_row {W : Test} {k : ℕ} (hw : Good k W) (n : Bool) {σ : ℝ} (hs : |σ| ≤ 1) :
    PowerCost (sectionAt n W σ 0 0) k (fun u _ => u) := by
  induction k generalizing W with
  | zero => exact (hw.fast.covered n hs (i:=0) (j:=0) (by decide)).choose_spec.base _
  | succ k ih =>
    obtain ⟨hf,U,S,T,hd,hu,hs',ht⟩ := hw
    have hn := nextRow_good (Good.lower (k:=k) (W:=W) ⟨hf,U,S,T,hd,hu,hs',ht⟩)
      hu hs' ht σ
    obtain ⟨A,ha,h⟩ := ih hn
    have hf' := (hf.covered n hs (i:=0) (j:=0) (by decide)).choose_spec
    have hg := (hn.fast.covered n hs (i:=0) (j:=0) (by decide)).choose_spec
    refine ⟨A,ha,fun r u v => ?_⟩
    rw [pow_succ',← mul_assoc,four_row hf' hg r u v (fun a b => row_deriv hd n σ r a b 0 0)]
    exact h r u v
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YFrequency
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem power_col {W : Test} {k : ℕ} (hw : Good k W) (n : Bool) {σ : ℝ}
    (hs : |σ| ≤ 1) {i j : ℕ} (hij : i+j+k ≤ 10) :
    PowerCost (sectionAt n W σ i j) k (fun _ v => v) := by
  induction k generalizing W i j with
  | zero => exact (hw.fast.covered n hs (i:=i) (j:=j) (by omega)).choose_spec.base _
  | succ k ih =>
    have hlow := hw.lower
    obtain ⟨hf,U,S,T,hd,hu,_,ht⟩ := hw
    have ha := nextCol_good hlow ht σ j
    have hb := nextSlope_good hlow hu j
    obtain ⟨A,hA,h₁⟩ := ih ha (i:=i+1) (j:=j) (by omega)
    obtain ⟨B,hB,h₂⟩ := ih hb (i:=i) (j:=j+1) (by omega)
    have hf' := (hf.covered n hs (i:=i) (j:=j) (by omega)).choose_spec
    have h₃ := (ha.fast.covered n hs (i:=i+1) (j:=j) (by omega)).choose_spec
    have h₄ := (hb.fast.covered n hs (i:=i) (j:=j+1) (by omega)).choose_spec
    refine ⟨A+B,by positivity,fun r u v => ?_⟩
    rw [pow_succ',← mul_assoc,four_col hf' (h₃.add h₄) r u v (fun a b =>
      column_deriv hf hd hs (i:=i) (j:=j) (by omega) n r a b),four_add h₃ h₄,add_mul]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_mul]
    exact add_le_add (h₁ r u v) (h₂ r u v)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YMax
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def band (u v : ℝ) := max 1 (max |u| |v|)
theorem band_one (u v : ℝ) : 1 ≤ band u v := le_max_left _ _
theorem band_pos (u v : ℝ) : 0 < band u v := zero_lt_one.trans_le (band_one _ _)
theorem band_first (u v : ℝ) : |u| ≤ band u v := (le_max_left _ _).trans (le_max_right _ _)
theorem band_second (u v : ℝ) : |v| ≤ band u v := (le_max_right _ _).trans (le_max_right _ _)
theorem band_cover (u v : ℝ) : (cover u v)⁻¹ ≤ 4 * band u v ^ 4 := by
  have h₁ := cauchy_pos u
  have h₂ := cauchy_pos v
  rw [cover,mul_inv]
  apply (mul_le_mul (cost_cauchy (band_one _ _) (band_first u v))
    (cost_cauchy (band_one _ _) (band_second u v)) (by positivity) (by positivity)).trans_eq
  ring
def FourierPrice (F : Test) := ∃ C : ℝ, 0 ≤ C ∧ ∀ r u v,
  ‖four (F r) u v‖ * band u v ^ 10 ≤ C * weight r
theorem four_price {W : Test} (h : Good 10 W) (n : Bool) {σ : ℝ} (hs : |σ| ≤ 1) :
    FourierPrice (sectionAt n W σ 0 0) := by
  have hx := h.fast.covered n hs (i:=0) (j:=0) (by decide)
  obtain ⟨C,hc,hg⟩ := hx.choose_spec.base (fun _ _ => 1)
  obtain ⟨A,ha,hf⟩ := power_row h n hs
  obtain ⟨B,hb,hh⟩ := power_col h n hs (i:=0) (j:=0) (by decide)
  refine ⟨C+A+B,by positivity,fun r u v => ?_⟩
  have hw := weight_pos r
  have h₁ := hg r u v
  rw [pow_zero,mul_one] at h₁
  unfold band
  rcases le_total (max |u| |v|) 1 with h₂|h₂
  · rw [max_eq_left h₂,one_pow,mul_one]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  rw [max_eq_right h₂]
  rcases le_total |u| |v| with h₃|h₃
  · rw [max_eq_right h₃]
    exact (hh r u v).trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  rw [max_eq_left h₃]
  exact (hf r u v).trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YChange
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def triangle (r : ℝ) (z : Pair) : Pair := (z.1, edge r z.1 z.2)
theorem slice_integrable {E : Type} [NormedAddCommGroup E] (g : ℝ → E) (r a : ℝ)
    (h : Integrable (fun b => g (edge r a b))) : Integrable g := by
  have hh := (integrable_comp_mul_left_iff (fun b => g (a+b)) (Real.exp_pos r).ne').mp h
  have he := hh.comp_sub_right a
  have aux (b : ℝ) : a+(b-a)=b := by ring
  simpa only [aux] using he
theorem slice_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (r a : ℝ) :
    (∫ b, g b) = Real.exp r • ∫ b, g (edge r a b) := by
  unfold edge
  rw [Measure.integral_comp_mul_left (fun t => g (a+t)),
    integral_add_left_eq_self g,abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
    smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]
theorem triangle_int {g : Pair → ℂ} (hm : Measurable g) (r : ℝ)
    (h : Integrable (g ∘ triangle r)) : Integrable g := by
  rw [Measure.volume_eq_prod] at h ⊢
  have he := (integrable_prod_iff h.aestronglyMeasurable).mp h
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [he.1] with a ha
    exact slice_integrable _ r a ha
  refine (he.2.const_mul (Real.exp r)).congr (.of_forall fun a => ?_)
  exact (slice_integral (fun b => ‖g (a,b)‖) r a).symm
theorem triangle_integral {g : Pair → ℂ} (hm : Measurable g) (r : ℝ)
    (h : Integrable (g ∘ triangle r)) :
    (∫ z, g z) = E r * ∫ w, g (triangle r w) := by
  have hh := triangle_int hm r h
  rw [Measure.volume_eq_prod,integral_prod _ hh, integral_prod (fun w => g (triangle r w)) h,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a => ?_)
  exact (slice_integral (fun b => g (a,b)) r a).trans Complex.real_smul
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YOrient
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def orient (j : Bool) (z : Pair) := if j then -z else z
def turn (j : Bool) (k : Signal) : Signal := fun z => k (orient j z)
def switched (n : Bool) (W : Test) (r : ℝ) := Spectral.trace (complementary n W) r
def horizontal (j : Bool) (p : Pair) := direction j * (p.2-p.1)
def vertical (j : Bool) (r : ℝ) (p : Pair) := direction j * Real.exp r * p.2
theorem direction_norm (j : Bool) : |direction j| = 1 := by cases j <;> simp [direction]
theorem orient_cont (j : Bool) : Continuous (orient j) := by
  cases j
  · exact continuous_id
  · exact continuous_neg
theorem read_turn (j : Bool) (k : Signal) (p : Pair) :
    Spectral.read (turn j k) p = ∫ z, k z * liftPair p (orient j z) := by
  cases j
  · rfl
  rw [Spectral.read,← integral_neg_eq_self (fun z => turn true k z * liftPair p z) volume]
  simp only [turn,orient,ite_true,neg_neg]
theorem lift_triangle (j : Bool) (r : ℝ) (p z : Pair) :
    liftPair p (orient j (triangle r z)) =
      E (direction j*(z.1+edge r z.1 z.2)) *
        wave (horizontal j p) z.1 * wave (vertical j r p) z.2 := by
  rw [lift_formula,mul_assoc,wave,wave,← exp_add]
  cases j <;> simp only [orient,triangle,horizontal,vertical,direction,ite_true,
    Bool.false_eq_true,ite_false,Prod.fst_neg,Prod.snd_neg,edge] <;> push_cast <;> ring_nf
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YRead
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def tested (n j : Bool) (W : Test) (r : ℝ) (p : Pair) : Signal :=
  fun z => switched n W r z * liftPair p (orient j z)
variable {W : Test}
theorem tested_meas (hw : Fast W) (n j : Bool) (r : ℝ) (p : Pair) :
    Measurable (tested n j W r p) :=
  (hw.across n r).measurable.mul (lift_meas measurable_const (orient_cont j).measurable)
theorem tested_pull (n j : Bool) (W : Test) (r : ℝ) (p : Pair) :
    tested n j W r p ∘ triangle r =
      mode (sectionAt n W (direction j) 0 0 r) (horizontal j p) (vertical j r p) := by
  funext z
  rw [Function.comp_apply,tested,lift_triangle,mode]
  simp only [switched,Spectral.trace,sectionAt,term,triangle,pow_zero,mul_one]
  ring
theorem tested_int (hw : Fast W) (n j : Bool) (r : ℝ) (p : Pair) :
    Integrable (tested n j W r p ∘ triangle r) := by
  rw [tested_pull]
  exact (hw.covered n (direction_norm j).le (i:=0) (j:=0) (by decide)).choose_spec.mode_int _ _ _
theorem switched_load (hw : Fast W) (n j : Bool) (r : ℝ) :
    Load (turn j (switched n W r)) := by
  refine ⟨(hw.across n r).measurable.comp (orient_cont j).measurable,?_⟩
  have ht := (triangle_int (tested_meas hw n j r 0) r (tested_int hw n j r 0)).norm
  simp only [tested,norm_mul,lift_norm] at ht
  cases j
  · exact ht
  simpa only [turn,orient,ite_true,neg_neg] using ht.comp_neg
theorem read_formula (hw : Fast W) (n j : Bool) (r : ℝ) (p : Pair) :
    Spectral.read (turn j (switched n W r)) p = E r *
      four (sectionAt n W (direction j) 0 0 r) (horizontal j p) (vertical j r p) := by
  have he := triangle_integral (tested_meas hw n j r p) r (tested_int hw n j r p)
  have hh := tested_pull n j W r p
  rw [read_turn]
  exact he.trans (congrArg (E r * ·) (integral_congr_ae (.of_forall (fun z => congrFun hh z))))
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YSymbol
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def tax (p : Pair) := (1+|p.1|)^3 * (1+|p.2|)^3
def fee (r : ℝ) := Real.exp (max r 0 - r)
theorem tax_one (p : Pair) : 1 ≤ tax p :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (by simp))
theorem symbol_price (j : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pair, ‖symbol (mult j) p‖ ≤ C * tax p := by
  obtain ⟨B,hB,h⟩ := transform_growth (GLPrime.Eisen.Higher.Voronoi.arch j)
    (Adjoint.params_bound data.k (!j))
  have hh (v : ℝ) : ‖mult j (line 1 v)‖ ≤ B * (1+|v|)^3 := by
    simpa only [Spectral.mult,line_im,show (2+1:ℕ)=3 by rfl] using h 1 (by simp) (line 1 v) (line_re _ _)
  refine ⟨B*B,by positivity,fun p => ?_⟩
  rw [symbol,norm_mul,norm_conj,tax,mul_mul_mul_comm B B]
  exact mul_le_mul (hh _) (hh _) (norm_nonneg _) (by positivity)
theorem fee_one (r : ℝ) : 1 ≤ fee r :=
  Real.one_le_exp (sub_nonneg.mpr (le_max_left _ _))
theorem horizontal_norm (j : Bool) (p : Pair) : |horizontal j p| = |p.2-p.1| := by
  rw [horizontal,abs_mul,direction_norm,one_mul]
theorem vertical_norm (j : Bool) (r : ℝ) (p : Pair) :
    |vertical j r p| = Real.exp r * |p.2| := by
  rw [vertical,abs_mul,abs_mul,direction_norm,one_mul,Real.abs_exp]
theorem tax_price (j : Bool) (r : ℝ) (p : Pair) :
    tax p ≤ 3^6 * fee r ^ 6 * band (horizontal j p) (vertical j r p) ^ 6 := by
  let B := band (horizontal j p) (vertical j r p)
  have he : 1 ≤ fee r * B := one_le_mul_of_one_le_of_one_le (fee_one _) (band_one _ _)
  have hd : |p.2-p.1| ≤ fee r * B := by
    rw [← horizontal_norm j]
    exact (band_first _ _).trans (le_mul_of_one_le_left (band_pos _ _).le (fee_one r))
  have hp : |p.2| ≤ fee r * B := by
    have hu : Real.exp r * |p.2| ≤ B := by rw [← vertical_norm j];exact band_second _ _
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (zero_le_one.trans (fee_one r)))
    rw [← mul_assoc,fee,← Real.exp_add,sub_add_cancel]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (le_max_right _ _))
  have h₁ : 1+|p.1| ≤ 3*(fee r*B) := by
    linarith [show |p.1| ≤ |p.2-p.1|+|p.2| by
      simpa using abs_sub (p.2-p.1) p.2]
  have h₂ : 1+|p.2| ≤ 3*(fee r*B) := by linarith
  rw [tax]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity)
      (pow_nonneg ((by positivity : 0 ≤ 1+|p.1|).trans h₁) _)).trans_eq
  unfold B
  ring
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YCoverIntegral
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def surface (r : ℝ) (p : Pair) := cover (p.2-p.1) (Real.exp r*p.2)
def area := (∫ x, cauchy x)^2
theorem surface_eq (j : Bool) (r : ℝ) (p : Pair) :
    cover (horizontal j p) (vertical j r p) = surface r p := by
  have hh : (horizontal j p)^2 = (p.2-p.1)^2 := by
    rw [← sq_abs,horizontal_norm,sq_abs]
  have hv : (vertical j r p)^2 = (Real.exp r*p.2)^2 := by
    rw [← sq_abs,vertical_norm,mul_pow,sq_abs,← mul_pow]
  rw [surface,cover,cover,cauchy,cauchy,hh,hv]
  rfl
theorem surface_pos (r : ℝ) (p : Pair) : 0 < surface r p := cover_pos _ _
theorem surface_int (r : ℝ) : Integrable (surface r) := by
  have hm : Continuous (surface r) := by
    unfold surface cover cauchy
    fun_prop (disch:=intro p; positivity)
  rw [Measure.volume_eq_prod,integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · exact .of_forall fun b => (cauchy_int.comp_sub_left b).mul_const _
  have hi := (cauchy_int.comp_mul_left' (Real.exp_pos r).ne').const_mul (∫ x, cauchy x)
  refine hi.congr (.of_forall fun b => ?_)
  simp only [Real.norm_of_nonneg (surface_pos _ _).le]
  simp only [surface,cover,integral_mul_const,
    integral_sub_left_eq_self cauchy]
theorem surface_integral (r : ℝ) : (∫ p, surface r p) = area * Real.exp (-r) := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (surface_int r)]
  simp only [surface,cover,integral_mul_const,integral_sub_left_eq_self cauchy,integral_const_mul]
  rw [Measure.integral_comp_mul_left cauchy,abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
    smul_eq_mul,area,Real.exp_neg]
  ring
theorem area_nonneg : 0 ≤ area := sq_nonneg _
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YBalance
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def rate (r : ℝ) := Real.exp (-6*r - 2*max r 0)
theorem rate_eq (r : ℝ) : fee r ^ 6 * weight r = rate r := by
  rw [fee,weight,rate,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf
theorem paid {A B r : ℝ} (hA : 0 ≤ A) (j : Bool) (p : Pair)
    (h : A * band (horizontal j p) (vertical j r p) ^ 10 ≤ B * weight r) :
    Real.exp r*A * tax p ≤ (4*3^6*B) * (Real.exp r*rate r) * surface r p := by
  have hf : 0 ≤ fee r := zero_le_one.trans (fee_one r)
  rw [← div_le_iff₀ (surface_pos _ _),div_eq_mul_inv]
  have hc := band_cover (horizontal j p) (vertical j r p)
  rw [surface_eq] at hc
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (tax_price j r p)
    (mul_nonneg (Real.exp_pos r).le hA)) hc (inv_nonneg.mpr (surface_pos _ _).le) (by positivity)
  apply hh.trans
  have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ (4*3^6*Real.exp r*fee r^6) by positivity)
  rw [← rate_eq]
  refine (le_of_eq ?_).trans (hu.trans_eq ?_) <;> ring
theorem read_paid {W : Test} (h : Good 10 W) (n j : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p,
      ‖Spectral.read (turn j (switched n W r)) p‖ * tax p ≤
        C * (Real.exp r*rate r) * surface r p := by
  obtain ⟨B,hb,h₁⟩ := four_price h n (direction_norm j).le
  refine ⟨4*3^6*B,by positivity,fun r p => ?_⟩
  rw [read_formula h.fast,norm_mul,E_norm]
  exact paid (norm_nonneg _) j p (h₁ _ _ _)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YModes
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test}
theorem direct_integrable (h : Good 10 W) (n : Bool) (r : ℝ) :
    Integrable (Spectral.read (Spectral.flip (switched n W r))) := by
  obtain ⟨C,_,hb⟩ := read_paid h n true
  have hm := read_meas (switched_load h.fast n true r).meas
  refine ((surface_int r).const_mul (C*(Real.exp r*rate r))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  exact (le_mul_of_one_le_right (norm_nonneg _) (tax_one p)).trans (hb r p)
theorem spectrum_paid (h : Good 10 W) (n j : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p, ‖spectrum (switched n W r) j p‖ ≤
        C * (Real.exp r*rate r) * surface r p := by
  obtain ⟨A,ha,hh⟩ := read_paid h n false
  obtain ⟨B,hb,hp⟩ := symbol_price j
  refine ⟨B*A,by positivity,fun r p => ?_⟩
  rw [Spectral.spectrum,norm_mul]
  apply (mul_le_mul_of_nonneg_right (hp p) (norm_nonneg _)).trans
  rw [mul_assoc B,mul_comm (tax p),mul_assoc B A,mul_assoc B (A*_)]
  exact mul_le_mul_of_nonneg_left (hh r p) hb
theorem dual_integrable (h : Good 10 W) (n : Bool) (r : ℝ) (j : Bool) :
    Integrable (spectrum (switched n W r) j) := by
  obtain ⟨C,_,hb⟩ := spectrum_paid h n j
  have hm := spectrum_meas (h.fast.across n r).measurable j
  exact ((surface_int r).const_mul _).mono' hm.aestronglyMeasurable (.of_forall (hb r))
theorem switched_modes (h : Good 10 W) (n : Bool) (r : ℝ) :
    Modes (switched n W r) :=
  ⟨switched_load h.fast n false r,switched_load h.fast n true r,
    direct_integrable h n r,dual_integrable h n r⟩
theorem spectrum_bound (h : Good 10 W) (n j : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, (∫ p, ‖spectrum (switched n W r) j p‖) ≤ C * rate r := by
  obtain ⟨A,ha,hp⟩ := spectrum_paid h n j
  refine ⟨A*area,mul_nonneg ha area_nonneg,fun r => ?_⟩
  apply (integral_mono (dual_integrable h n r j).norm ((surface_int r).const_mul _)
    (hp r)).trans_eq
  rw [integral_const_mul,surface_integral,Real.exp_neg]
  field_simp
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YImage
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def result (n : Bool) (W : Test) (p : Bool) := imageOf (complementary n W) p
variable {W : Test}
theorem transformed (h : Good 10 W) (n : Bool) :
    Relates (complementary n W) (result n W) :=
  relates (switched_modes h n) (h.fast.across n)
theorem image_bound (h : Good 10 W) (n p : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s t, ‖result n W p r s t‖ ≤ C * Real.exp (s+t-2*max r 0) := by
  obtain ⟨A,ha,hb⟩ := spectrum_bound h n p
  refine ⟨‖jac‖*A,by positivity,fun r s t => ?_⟩
  change ‖jac * synth (spectrum (switched n W r) p) (s+3*r) (t+3*r)‖ ≤ _
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (synth_bound (dual_integrable h n r p) _ _)
    (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb r)
    (Real.exp_pos _).le) (norm_nonneg _)).trans_eq
  rw [mul_assoc A,rate,← Real.exp_add,← mul_assoc]
  ring_nf
theorem image_scale (h : Good 10 W) (n p : Bool) {η : ℝ} (he : 0 ≤ η) (he' : η ≤ 2) :
    ∃ C, Mild (result n W p) η C := by
  obtain ⟨C,hc,hb⟩ := image_bound h n p
  refine ⟨C,he,hc,fun r s t => (hb _ _ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)) hc
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) he).trans
    (mul_le_mul_of_nonneg_right he' (le_max_right _ _))
theorem image_price (h : Good 10 W) (n p : Bool) :
    ∃ C, Price (result n W p) C := by
  obtain ⟨C,_,hc,hb⟩ := image_scale h n p (η:=2) (by norm_num) le_rfl
  exact ⟨C,hc,hb⟩
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YPhysical
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def expTail (z : Pair) := Quartic.Band.tail z.1 * Quartic.Band.tail z.2
theorem expTail_int : Integrable expTail := by
  rw [Measure.volume_eq_prod]
  exact Quartic.Band.tail_int.mul_prod Quartic.Band.tail_int
theorem expTail_pos (z : Pair) : 0 < expTail z :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)
theorem Fast.physical {W : Test} (h : Fast W) (n : Bool) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r (z : Pair),
    ‖switched n W r z‖ ≤ A * Real.exp (-8*r) * (expTail z)^2 := by
  obtain ⟨C,hc,h⟩ := h.bound
  refine ⟨2^8*C,by positivity,fun r z => ?_⟩
  obtain ⟨a,b⟩ := z
  by_cases hz : delta n a b = 0
  · simp only [switched,Spectral.trace,complementary,ite_eq_left hz,norm_zero]
    positivity
  let u := offset n r a b
  have hr : 1 ≤ size u a b := size_one _ _ _
  have he : (expTail (a,b))⁻¹ ≤ size u a b := by
    simp only [expTail,Quartic.Band.tail,size,← Real.exp_add,← Real.exp_neg,Real.exp_le_exp]
    linarith [abs_nonneg u]
  have hs := expTail_pos (a,b)
  have hf : (Real.exp (8*r)) * ((expTail (a,b))⁻¹)^2 ≤ 2^8 * (size u a b)^40 := by
    have hh : Real.exp r ≤ 2*size u a b := size_large hz _
    have ht := pow_le_pow_left₀ (Real.exp_pos _).le hh 8
    rw [show (8:ℝ)=↑(8:ℕ) by norm_num,Real.exp_nat_mul]
    apply (mul_le_mul ht (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by positivity)).trans
    rw [mul_pow, mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) (by norm_num)
  change ‖complementary n W r a b‖ ≤ _
  rw [complementary,ite_eq_right hz,neg_mul,Real.exp_neg,mul_assoc (2^8*C),
    ← inv_inv ((expTail (a,b))^2),← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),← inv_pow]
  apply (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h u a b) (by norm_num)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YRecenter
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def diagShift (r : ℝ) : Pair := (3*r,3*r)
def recentered (n : Bool) (W : Test) (r : ℝ) (z : Pair) :=
  switched n W r (z-diagShift r)
theorem delta_shift (n : Bool) (s t r : ℝ) :
    delta n (s-3*r) (t-3*r) = Real.exp (3*r) * delta n s t := by
  cases n <;> simp only [delta,Bool.false_eq_true,ite_false,ite_true,
    show -(s-3*r) = 3*r + -s by ring,show -(t-3*r) = 3*r + -t by ring,Real.exp_add,
    ← mul_sub,← mul_add,abs_mul,Real.abs_exp]
theorem recenter_eq (n : Bool) (W : Test) (r : ℝ) (z : Pair) :
    recentered n W r z = if delta n z.1 z.2 = 0 then 0 else
      W (Real.log (delta n z.1 z.2)+2*r) (z.1-3*r) (z.2-3*r) := by
  simp only [recentered,switched,Spectral.trace,complementary,diagShift,
    Prod.fst_sub,Prod.snd_sub,delta_shift]
  by_cases hz : delta n z.1 z.2=0
  · simp [hz]
  rw [ite_eq_right hz,ite_eq_right (mul_ne_zero (Real.exp_pos _).ne' hz),
    Real.log_mul (Real.exp_pos _).ne' hz,Real.log_exp]
  ring_nf
def directionTest (U S T : Test) := combine (-2) 3 3 U S T
theorem recenter_deriv {W U S T : Test} (h : Differential W U S T) (n : Bool)
    (z : Pair) (r : ℝ) :
    HasDerivAt (fun v => recentered n W v z) (-recentered n (directionTest U S T) r z) r := by
  simp only [recenter_eq]
  by_cases hz : delta n z.1 z.2=0
  · simp only [ite_eq_left hz,neg_zero];exact hasDerivAt_const _ _
  simp only [ite_eq_right hz]
  have hu : HasDerivAt (fun v => Real.log (delta n z.1 z.2)+2*v) (2*1) r :=
    ((hasDerivAt_id' r).const_mul 2).const_add _
  have hs (a : ℝ) : HasDerivAt (fun v => a-3*v) (-(3*1)) r :=
    ((hasDerivAt_id' r).const_mul 3).const_sub a
  convert h hu (hs z.1) (hs z.2) using 1
  unfold directionTest combine
  push_cast
  ring
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YPrimitive
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test}
theorem expTail_le (z : Pair) : expTail z ≤ 1 :=
  mul_le_one₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))) (Quartic.Band.tail_nn _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
theorem recenter_bound (h : Fast W) (n : Bool) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r z, ‖recentered n W r z‖ ≤ A * Real.exp (-8*r) := by
  obtain ⟨A,ha,hb⟩ := h.physical n
  refine ⟨A,ha,fun r z => (hb r _).trans ?_⟩
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (expTail_pos _).le (expTail_le _))
theorem recenter_cont (h : Fast W) (n : Bool) (z : Pair) :
    Continuous (fun r => recentered n W r z) := by
  simp_rw [recenter_eq]
  split
  · exact continuous_const
  exact h.cont.comp (show Continuous (fun r : ℝ =>
    ((Real.log (delta n z.1 z.2)+2*r,z.1-3*r,z.2-3*r) : Triple)) by fun_prop)
theorem recenter_int (h : Fast W) (n : Bool) (z : Pair) (r : ℝ) :
    IntegrableOn (fun v => recentered n W v z) (Set.Ioi r) := by
  obtain ⟨C,_,hc⟩ := recenter_bound h n
  exact ((integrableOn_exp_mul_Ioi (show (-8:ℝ)<0 by norm_num) r).const_mul C).mono'
    (recenter_cont h n z).aestronglyMeasurable (.of_forall fun v => hc v z)
theorem recenter_limit (h : Fast W) (n : Bool) (z : Pair) :
    Tendsto (fun r => recentered n W r z) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := recenter_bound h n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => hc v z) ?_
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show (-8:ℝ)<0 by norm_num))).const_mul C
theorem primitive {U S T : Test} (h : Differential W U S T) (hw : Fast W)
    (hd : Fast (directionTest U S T)) (n : Bool) (z : Pair) (r : ℝ) :
    recentered n W r z = ∫ v in Set.Ioi r, recentered n (directionTest U S T) v z := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => recenter_deriv h n z v)
    (recenter_int hd n z r).neg (recenter_limit hw n z)
  rw [integral_neg,zero_sub,neg_inj] at he
  exact he.symm
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YMeas
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test}
theorem recenter_meas (h : Fast W) (n : Bool) :
    Measurable (Function.uncurry (recentered n W)) := by
  change Measurable (fun x : ℝ × Pair => recentered n W x.1 x.2)
  simp only [recenter_eq]
  have hd : Measurable (fun x : ℝ × Pair => delta n x.2.1 x.2.2) :=
    (delta_cont n).measurable.comp measurable_snd
  refine Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const ?_
  exact h.cont.measurable.comp (show Measurable (fun x : ℝ × Pair =>
    ((Real.log (delta n x.2.1 x.2.2)+2*x.1,x.2.1-3*x.1,x.2.2-3*x.1) : Triple)) by fun_prop)
theorem recenter_spectrum_meas (h : Fast W) (n p : Bool) :
    Measurable (fun x : ℝ × Pair => spectrum (recentered n W x.1) p x.2) := by
  refine ((symbol_cont (mult_strip p)).measurable.comp measurable_snd).mul ?_
  unfold Spectral.read
  apply param_meas
  exact ((recenter_meas h n).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (lift_meas (measurable_snd.comp measurable_fst) measurable_snd)
theorem recenter_read (n : Bool) (W : Test) (r : ℝ) (q : Pair) :
    Spectral.read (recentered n W r) q =
      Spectral.read (switched n W r) q * liftPair q (diagShift r) := by
  simp only [Spectral.read,← integral_mul_const,mul_assoc,← lift_add]
  rw [← integral_sub_right_eq_self (fun z =>
    switched n W r z * liftPair q (z + diagShift r)) (diagShift r)]
  simp only [sub_add_cancel,recentered]
theorem recenter_spectrum (n : Bool) (W : Test) (r : ℝ) (p : Bool) (q : Pair) :
    spectrum (recentered n W r) p q =
      spectrum (switched n W r) p q * liftPair q (diagShift r) := by
  rw [Spectral.spectrum,Spectral.spectrum,recenter_read,mul_assoc]
theorem result_eq (n : Bool) (W : Test) (p : Bool) (r s t : ℝ) :
    result n W p r s t = Spectral.image (recentered n W r) p s t := by
  change jac * (∫ q, spectrum (switched n W r) p q * liftPair q ((s,t) + diagShift r)) =
    jac * (∫ q, spectrum (recentered n W r) p q * liftPair q (s,t))
  simp only [recenter_spectrum,lift_add,mul_assoc,mul_comm (liftPair _ (s,t))]
theorem result_meas (h : Fast W) (n p : Bool) (s t : ℝ) :
    Measurable (fun r => result n W p r s t) := by
  simp only [result_eq,Spectral.image,scaleBy,synth]
  exact measurable_const.mul (param_meas ((recenter_spectrum_meas h n p).mul
    (lift_meas measurable_snd measurable_const)))
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YSwap
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem swap_identity {F : ℝ → Pair → ℂ} (h : Measurable (Function.uncurry F))
    (hi : ∀ v, Integrable (F v))
    (hb : ∃ C : ℝ, ∀ v, (∫ z, ‖F v z‖) ≤ C * Real.exp (-2*v)) (r : ℝ) :
    (∫ v in Set.Ioi r, ∫ z, F v z) = ∫ z, ∫ v in Set.Ioi r, F v z := by
  apply integral_integral_swap
  rw [integrable_prod_iff h.aestronglyMeasurable]
  refine ⟨.of_forall hi,?_⟩
  obtain ⟨C,hc⟩ := hb
  refine ((integrableOn_exp_mul_Ioi (show (-2:ℝ)<0 by norm_num) r).const_mul C).mono'
    h.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hc v
theorem expTail_height (z : Pair) : expTail z * height z ≤ 1 := by
  simp only [expTail,Quartic.Band.tail,Spectral.height,← Real.exp_add,Real.exp_le_one_iff]
  linarith [le_abs_self z.1,le_abs_self z.2]
theorem height_shift (r : ℝ) : height (diagShift r) = Real.exp (6*r) := by
  unfold diagShift Spectral.height
  simp only
  ring_nf
theorem shifted_decay {W : Test} (h : Fast W) (n : Bool) :
    ∃ A : ℝ, ∀ r (z : Pair), ‖recentered n W r z‖ * height z ≤
      A * Real.exp (-2*r) * expTail (z - diagShift r) := by
  obtain ⟨A,ha,hp⟩ := h.physical n
  refine ⟨A,fun r z => ?_⟩
  let x := z - diagShift r
  have hh : height z = height x * Real.exp (6*r) := by
    rw [← height_shift,← height_add,sub_add_cancel]
  rw [hh]
  apply (mul_le_mul_of_nonneg_right (hp r x)
    (mul_pos (height_pos x) (Real.exp_pos _)).le).trans
  calc
    _ = A * Real.exp (-2*r) * expTail x * (expTail x * height x) := by
      rw [show -2*r = -8*r+6*r by ring,Real.exp_add];ring
    _ ≤ _ := mul_le_of_le_one_right
      (mul_nonneg (by positivity) (expTail_pos _).le) (expTail_height _)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YReadPrimitive
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W U S T : Test}
theorem swap_read (h : Fast W) (n : Bool) (q : Pair) (r : ℝ) :
    (∫ v in Set.Ioi r, Spectral.read (recentered n W v) q) =
      ∫ z, ∫ v in Set.Ioi r, recentered n W v z * liftPair q z := by
  obtain ⟨A,hp⟩ := shifted_decay h n
  have hm : Measurable (fun x : ℝ × Pair => recentered n W x.1 x.2 * liftPair q x.2) :=
    (recenter_meas h n).mul (lift_meas measurable_const measurable_snd)
  have hb (v : ℝ) (z : Pair) : ‖recentered n W v z * liftPair q z‖ ≤
      A * Real.exp (-2*v) * expTail (z - diagShift v) := by
    rw [norm_mul,lift_norm]
    exact hp v z
  have hi (v : ℝ) : Integrable (fun z => recentered n W v z * liftPair q z) :=
    ((expTail_int.comp_sub_right (diagShift v)).const_mul _).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hb v))
  refine swap_identity (F:=fun v z => recentered n W v z * liftPair q z) hm hi ⟨A*(∫ z, expTail z),fun v => ?_⟩ r
  apply (integral_mono (hi v).norm
    ((expTail_int.comp_sub_right (diagShift v)).const_mul _) (hb v)).trans_eq
  rw [integral_const_mul,integral_sub_right_eq_self,mul_right_comm]
theorem read_primitive (h : Differential W U S T) (hw : Fast W)
    (hd : Fast (directionTest U S T)) (n : Bool) (q : Pair) (r : ℝ) :
    Spectral.read (recentered n W r) q =
      ∫ v in Set.Ioi r, Spectral.read (recentered n (directionTest U S T) v) q := by
  rw [swap_read hd]
  simp only [Spectral.read,integral_mul_const,← primitive h hw hd]
theorem spectrum_primitive (h : Differential W U S T) (hw : Fast W)
    (hd : Fast (directionTest U S T)) (n p : Bool) (q : Pair) (r : ℝ) :
    spectrum (recentered n W r) p q =
      ∫ v in Set.Ioi r, spectrum (recentered n (directionTest U S T) v) p q := by
  simp only [Spectral.spectrum,integral_const_mul,← read_primitive h hw hd]
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YSynthPrimitive
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W U S T : Test}
theorem swap_synth (h : Good 10 W) (n p : Bool) (z : Pair) (r : ℝ) :
    (∫ v in Set.Ioi r, synth (spectrum (recentered n W v) p) z.1 z.2) =
      ∫ q, ∫ v in Set.Ioi r, spectrum (recentered n W v) p q * liftPair q z := by
  obtain ⟨A,ha,hp⟩ := spectrum_bound h n p
  refine swap_identity (F:=fun v q => spectrum (recentered n W v) p q * liftPair q z)
    ((recenter_spectrum_meas h.fast n p).mul (lift_meas measurable_snd measurable_const))
    (fun v => ?_) ⟨A*height z,fun v => ?_⟩ r
  · simp only [recenter_spectrum,mul_assoc,← lift_add]
    exact synth_integrable (dual_integrable h n v p) _
  simp only [recenter_spectrum,mul_assoc,← lift_add,norm_mul,lift_norm]
  rw [integral_mul_const,height_add,height_shift]
  have hz := height_pos z
  apply (mul_le_mul_of_nonneg_right (hp v) (by positivity)).trans
  rw [rate,← mul_assoc A (height z)]
  have he : -6*v - 2*max v 0 + 6*v ≤ -2*v := by linarith [le_max_left v 0]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg ha hz.le))
  rw [Real.exp_add]
  exact le_of_eq (by ring)
theorem result_primitive (h : Differential W U S T) (hw : Fast W)
    (hd : Good 10 (directionTest U S T)) (n p : Bool) (s t r : ℝ) :
    result n W p r s t = ∫ v in Set.Ioi r, result n (directionTest U S T) p v s t := by
  simp only [result_eq,Spectral.image,scaleBy,integral_const_mul]
  rw [swap_synth hd n p (s,t)]
  simp only [synth,integral_mul_const,← spectrum_primitive h hw hd.fast]
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YCost
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def envelope (a r : ℝ) := Real.exp (a*r - 2*max r 0)
theorem envelope_int {a : ℝ} (ha : 0 < a) (hb : a < 2) : Integrable (envelope a) := by
  have hm : AEStronglyMeasurable (envelope a) volume :=
    (show Continuous (envelope a) by unfold envelope;fun_prop).aestronglyMeasurable
  have h₁ : IntegrableOn (envelope a) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).mono' hm.restrict ?_
    filter_upwards with r
    rw [envelope,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    linarith [le_max_right r 0]
  have h₂ : IntegrableOn (envelope a) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (sub_neg.mpr hb) 0).mono' hm.restrict ?_
    filter_upwards with r
    rw [envelope,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    linarith [le_max_left r 0]
  simpa using h₁.union h₂
variable {g : Face} {C θ : ℝ}
theorem cost_bound (hg : ∀ z, Measurable (g z))
    (hd : ∀ z r, ‖g z r‖ ≤ C * Real.exp (θ*z-2*max r 0))
    {a : ℝ} (ha : 0 < a) (hb : a < 2) (z : ℝ) :
    Integrable (tilted a (g z)) ∧
      (∫ r, tilted a (g z) r) ≤ C * (∫ r, envelope a r) * Real.exp (θ*z) := by
  have hh (r : ℝ) : tilted a (g z) r ≤ C * Real.exp (θ*z) * envelope a r := by
    apply (mul_le_mul_of_nonneg_left (hd z r) (Real.exp_pos (a*r)).le).trans_eq
    rw [envelope,mul_left_comm,mul_assoc C,← Real.exp_add,← Real.exp_add]
    ring_nf
  have hi := (envelope_int ha hb).const_mul (C * Real.exp (θ*z))
  have ht : Integrable (tilted a (g z)) := by
    refine hi.mono' (by have hm := hg z;unfold tilted;apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (by unfold tilted;positivity)]
    exact hh r
  refine ⟨ht,(integral_mono ht hi hh).trans_eq ?_⟩
  rw [integral_const_mul,mul_right_comm]
theorem from_primitive {W : Test} (hg : ∀ z, Measurable (g z))
    (hr : ∀ z r, W r z z = ∫ s in Set.Ioi r, g z s)
    (hθ : 0 < θ) (hc : 0 ≤ C)
    (hd : ∀ z r, ‖g z r‖ ≤ C * Real.exp (θ*z-2*max r 0)) :
    ∃ A, Profile W g θ loss A := by
  have h := cost_bound hg hd (a:=loss) (by norm_num [loss]) (by norm_num [loss])
  refine ⟨C * (∫ r, envelope loss r),hθ,by norm_num [loss],by norm_num [loss],
    mul_nonneg hc (integral_nonneg fun _ => (Real.exp_pos _).le),fun z => ?_,
    fun z => (h z).1,fun z => (h z).2⟩
  refine ⟨hg z,(cost_bound hg hd (a:=1) (by norm_num) (by norm_num) z).1,fun r => ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact hr z r
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YReversible
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test}
theorem Good.terminal (h : Good 11 W) (n p : Bool) : Terminal (result n W p) := by
  have hw : Good 10 W := Good.lower h
  refine ⟨image_price hw n p,image_scale hw n p (by norm_num [loss]) (by norm_num [loss]),?_⟩
  obtain ⟨hf,U,S,T,hd,hu,hs,ht⟩ := h
  have h' : Good 10 (directionTest U S T) := hu.combine hs ht _ _ _
  obtain ⟨C,hc,hb⟩ := image_bound h' n p
  refine ⟨fun z r => result n (directionTest U S T) p r z z,from_primitive
    (fun z => result_meas h'.fast n p z z)
    (fun z r => result_primitive hd hf h' n p z z r) (by norm_num) hc (fun z r => ?_)⟩
  rw [two_mul]
  exact hb r z z
theorem Good.reversible (h : Good 11 W) (n : Bool) : Reversible n W :=
  ⟨result n W,transformed (Good.lower h) n,h.terminal n⟩
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YOriginal
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test}
theorem Fast.estimate (h : Fast W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s t v, -40*(|r|+|s|+|t|) ≤ v →
      ‖W r s t‖ ≤ C * Real.exp v := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine ⟨C,hc,fun r s t v hv => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) hc)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  simpa only [size,← Real.exp_nat_mul,Nat.cast_ofNat] using hb r s t
theorem Fast.price (h : Fast W) : ∃ C, Price W C := by
  obtain ⟨C,hc,hb⟩ := h.estimate
  refine ⟨C,hc,fun r s t => hb r s t _ ?_⟩
  linarith [abs_nonneg r,abs_nonneg s,abs_nonneg t,le_abs_self r,neg_le_abs s,neg_le_abs t]
theorem Fast.valid (h : Fast W) (n : Bool) : Valid n W := h.price.choose_spec.summable n
theorem Fast.diagonal (h : Fast W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z r, ‖W r z z‖ ≤ C * Real.exp (loss*z - 2*max r 0) := by
  obtain ⟨C,hc,hb⟩ := h.estimate
  refine ⟨C,hc,fun z r => hb r z z _ ?_⟩
  unfold loss
  have hh : max r 0 ≤ |r| := max_le (le_abs_self _) (abs_nonneg _)
  linarith [neg_le_abs z,abs_nonneg z,abs_nonneg r]
theorem Fast.diag_cont (h : Fast W) (z : ℝ) :
    Continuous (fun r => W r z z) :=
  h.cont.comp (show Continuous (fun r => ((r,z,z):Triple)) by fun_prop)
theorem Fast.diag_int (h : Fast W) (z r : ℝ) :
    IntegrableOn (fun v => W v z z) (Set.Ioi r) := by
  obtain ⟨C,_,hc⟩ := h.price
  refine ((integrableOn_exp_mul_Ioi (show (-2:ℝ)<0 by norm_num) r).const_mul
    (C * Real.exp (z+z))).mono' (h.diag_cont z).aestronglyMeasurable ?_
  filter_upwards with v
  rw [mul_assoc,← Real.exp_add,neg_mul,← sub_eq_add_neg]
  exact hc _ _ _
theorem Fast.diag_limit (h : Fast W) (z : ℝ) :
    Tendsto (fun v => W v z z) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h.price
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => hc v z z) ?_
  simp_rw [sub_eq_add_neg,Real.exp_add,← neg_mul]
  simpa [Real.exp_add] using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (show (-2:ℝ)<0 by norm_num))).const_mul (Real.exp (z+z))).const_mul C
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YExpansion
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W U S T : Test} {H : Bool → Test}
def source (U : Test) : Face := fun z r => -U r z z
theorem Differential.repr (hd : Differential W U S T) (hw : Fast W) (hu : Fast U) (z r : ℝ) :
    W r z z = ∫ v in Set.Ioi r, source U z v := by
  have h (v : ℝ) : HasDerivAt (fun t => W t z z) (U v z z) v := by
    simpa using hd (hasDerivAt_id' v) (hasDerivAt_const v z) (hasDerivAt_const v z)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => h v)
    (hu.diag_int z r) (hw.diag_limit z)
  simp only [source,integral_neg,he,zero_sub,neg_neg]
theorem Differential.profile (hd : Differential W U S T) (hw : Fast W) (hu : Fast U) :
    ∃ A, Profile W (source U) loss loss A := by
  obtain ⟨C,hc,hb⟩ := hu.diagonal
  refine from_primitive (fun z => (hu.diag_cont z).neg.measurable)
    (hd.repr hw hu) (by norm_num [loss]) hc (fun z r => ?_)
  rw [source,norm_neg]
  exact hb z r
theorem Good.initial (h : Good 11 W) (hd : Differential W U S T) (hu : Fast U) :
    Initial W (source U) :=
  ⟨h.fast.valid false,hd.profile h.fast hu,h.reversible false⟩
theorem Good.partner (h : Good 11 W) : Partner W := by
  refine ⟨h.fast.valid,?_,h.reversible⟩
  obtain ⟨hw,U,S,T,hd,hu,_,_⟩ := h
  exact ⟨_,hd.profile hw hu.fast⟩
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- TestFunc.ZReflection
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem cosine_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_add_le (cexp (z*I)) (cexp (-z*I))
  rw [← two_cos,norm_mul,norm_ofNat,norm_exp,norm_exp] at h
  simp only [mul_re,I_re,I_im,neg_re,neg_im,mul_zero,mul_one,zero_sub,neg_neg] at h
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im),Real.exp_le_exp.mpr (neg_le_abs z.im)]
theorem gamma_center (v : ℝ) : ‖(Gammaℝ (line 1 v))⁻¹‖ ≤ Real.exp (Real.pi/2 * |v|) := by
  have hh : ‖(Gammaℝ (line 1 v))⁻¹‖^2 = ‖Complex.cos (Real.pi * (↑v*I) / 2)‖ := by
    rw [← inv_inv (Complex.cos _),← Gammaℝ_one_sub_mul_Gammaℝ_one_add,
      mul_inv,norm_mul,show 1 - ↑v*I = conj (line 1 v) by simp [line,sub_eq_add_neg],
      show 1 + ↑v*I = line 1 v by simp [line],
      Gammaℝ_conj,← map_inv₀,RCLike.norm_conj,sq]
  have ht := hh.trans_le (cosine_bound _)
  simp only [div_ofNat_im,mul_im,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,
    mul_zero,mul_one,add_zero,abs_div,abs_mul,abs_of_pos Real.pi_pos,
    abs_of_pos (show (0:ℝ)<2 by norm_num)] at ht
  rw [show Real.pi*|v|/2 = Real.pi/2 * |v| by ring] at ht
  by_cases h : ‖(Gammaℝ (line 1 v))⁻¹‖ ≤ 1
  · exact h.trans (Real.one_le_exp (by positivity))
  exact (le_self_pow₀ (le_of_not_ge h) (by norm_num : (2:ℕ) ≠ 0)).trans ht
theorem gamma_compare {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(Gammaℝ s)⁻¹‖ ≤ ‖(Gammaℝ (line 1 s.im))⁻¹‖ * ‖(Gammaℝ s.re)⁻¹‖ := by
  simp only [norm_inv,← mul_inv]
  apply inv_anti₀ (by
    have h₁ := Gammaℝ_ne_zero_of_re_pos (s:=line 1 s.im) (by simp)
    have h₂ := Gammaℝ_ne_zero_of_re_pos (s:=↑s.re) (by simp;linarith)
    positivity)
  simpa only [line_re,ofReal_one,Gammaℝ_one,norm_one,mul_one] using
    gammaR_order (z:=line 1 s.im) (u:=s) (by simp) (by simpa) (by simp)
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZGrowth
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem self_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
theorem gamma_step (s : ℂ) :
    ‖(Gammaℝ s)⁻¹‖ ≤ ‖s‖ * ‖(Gammaℝ (s+2))⁻¹‖ := by
  by_cases hg : Gammaℝ s = 0
  · rw [hg,inv_zero,norm_zero];positivity
  have hn : s ≠ 0 := by
    rintro rfl
    exact hg (Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩)
  have h' : Gammaℝ (s+2) ≠ 0 := by
    rw [Gammaℝ_add_two hn]
    exact div_ne_zero (div_ne_zero (mul_ne_zero hg hn) two_ne_zero)
      (ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [norm_inv,norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr h'),
    inv_mul_le_iff₀ (norm_pos_iff.mpr hg)]
  exact Edge.gamma_ratio hn
theorem gamma_base (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 1 ≤ z.re → |z.re| ≤ R →
      ‖(Gammaℝ z)⁻¹‖ ≤ Real.exp (A*(1+|z.im|)) := by
  obtain ⟨B,hb⟩ := (isCompact_Icc (a:=1) (b:=R)).exists_bound_of_continuousOn
    ((differentiable_Gammaℝ_inv.continuous.comp continuous_ofReal).continuousOn)
  refine ⟨|B|+Real.pi/2,by positivity,fun z hz hr => (gamma_compare hz).trans ?_⟩
  have ht : ‖(Gammaℝ z.re)⁻¹‖ ≤ Real.exp |B| :=
    (hb _ ⟨hz,(le_abs_self _).trans hr⟩).trans ((le_abs_self _).trans (self_exp _))
  apply (mul_le_mul (gamma_center _) ht (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [Real.pi_pos,mul_nonneg (abs_nonneg B) (abs_nonneg z.im)]
theorem pow_growth {z : ℂ} {R : ℝ} (h : |z.re| ≤ R) :
    ‖z‖ ≤ Real.exp ((R+1)*(1+|z.im|)) := by
  have hr := (abs_nonneg _).trans h
  exact (norm_le_abs_re_add_abs_im z).trans ((show |z.re|+|z.im| ≤ (R+1)*(1+|z.im|) by
    nlinarith [mul_nonneg hr (abs_nonneg z.im)]).trans (self_exp _))
theorem gamma_strip (k : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 1-2*k ≤ z.re → |z.re| ≤ R →
      ‖(Gammaℝ z)⁻¹‖ ≤ Real.exp (A*(1+|z.im|)) := by
  induction k generalizing R with
  | zero => simpa using gamma_base R
  | succ k ih =>
    obtain ⟨A,ha,hp⟩ := ih (R+2) (by positivity)
    refine ⟨R+1+A,by positivity,fun z hz hs => (gamma_step z).trans ?_⟩
    have hh := hp (z+2) (by push_cast at hz;simp;linarith)
      (by simp;exact (abs_add_le _ _).trans (by simpa))
    rw [add_mul,Real.exp_add]
    rw [show (z+2).im=z.im by simp] at hh
    exact mul_le_mul (pow_growth hs) hh (norm_nonneg _) (Real.exp_pos _).le
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZModerate
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
structure Moderate (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  grow : ∀ R : ℝ, 0 ≤ R → ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re| ≤ R →
    ‖F z‖ ≤ Real.exp (A*(1+|z.im|))
variable {F G : ℂ → ℂ}
theorem Moderate.mul (h : Moderate F) (g : Moderate G) : Moderate (fun z => F z * G z) := by
  refine ⟨h.diff.mul g.diff,fun R hr => ?_⟩
  obtain ⟨A,ha,hp⟩ := h.grow R hr
  obtain ⟨B,hb,hq⟩ := g.grow R hr
  refine ⟨A+B,by positivity,fun z hz => ?_⟩
  rw [add_mul,Real.exp_add,norm_mul]
  exact mul_le_mul (hp _ hz) (hq _ hz) (norm_nonneg _) (Real.exp_pos _).le
theorem Moderate.one : Moderate (fun _ => 1) :=
  ⟨differentiable_const _,fun _ _ => ⟨0,le_rfl,fun _ _ => by simp⟩⟩
theorem Moderate.prod {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, Moderate (f i)) : Moderate (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using Moderate.one
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a).mul ih
theorem Moderate.id : Moderate (fun z => z) :=
  ⟨differentiable_id,fun R hr => ⟨R+1,by positivity,fun _ hz => pow_growth hz⟩⟩
theorem Moderate.neg (h : Moderate F) : Moderate (fun z => F (-z)) := by
  refine ⟨h.diff.comp (differentiable_id.neg),fun R hr => ?_⟩
  obtain ⟨A,ha,hp⟩ := h.grow R hr
  exact ⟨A,ha,fun z hz => by simpa using hp (-z) (by simpa)⟩
theorem Moderate.addReal (h : Moderate F) (v : ℝ) : Moderate (fun z => F (z+v)) := by
  refine ⟨h.diff.comp (differentiable_id.add_const _),fun R hr => ?_⟩
  obtain ⟨A,ha,hp⟩ := h.grow (R+|v|) (by positivity)
  refine ⟨A,ha,fun z hz => ?_⟩
  have hh : |(z+v).re| ≤ R+|v| := by
    rw [add_re,ofReal_re]
    exact (abs_add_le _ _).trans (add_le_add_left hz _)
  simpa using hp _ hh
theorem inverseGamma : Moderate (fun z => (Gammaℝ z)⁻¹) := by
  refine ⟨differentiable_Gammaℝ_inv,fun R hr => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (R+1)
  obtain ⟨A,ha,hp⟩ := gamma_strip k R hr
  exact ⟨A,ha,fun z hz => hp z (by linarith [neg_le_abs z.re]) hz⟩
theorem inverseFactor {d : ℕ} (a : Fin d → ℕ) :
    Moderate (fun z => (Edge.factor a (1/2+z))⁻¹) := by
  have h := Moderate.prod univ (fun i z => (Gammaℝ (z+((1/2+(a i:ℝ)/2 : ℝ):ℂ)))⁻¹)
    (fun i => inverseGamma.addReal _)
  simp only [Edge.factor,prod_inv_distrib,ofReal_add,ofReal_div,ofReal_one,ofReal_ofNat,
    ofReal_natCast,← add_assoc,add_comm _ (1/2:ℂ)] at h ⊢
  exact h
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZPacket
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def heat (F : ℂ → ℂ) (z : ℂ) := cexp (z^2) * F z
def integrand (F : ℂ → ℂ) (x : ℝ) (z : ℂ) := heat F z * cexp (z*x)
def signal (F : ℂ → ℂ) (x : ℝ) := verticalInt (integrand F x) 0
def advance (F : ℂ → ℂ) (z : ℂ) := z * F z
variable {F : ℂ → ℂ}
theorem Moderate.advance (h : Moderate F) : Moderate (Packets.advance F) :=
  Moderate.id.mul h
theorem Moderate.heat_diff (h : Moderate F) : Differentiable ℂ (heat F) :=
  (show Differentiable ℂ (fun z : ℂ => cexp (z^2)) by fun_prop).mul h.diff
theorem Moderate.heat_bound (h : Moderate F) (R : ℝ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ R → ‖heat F z‖ ≤ C * gauss z.im := by
  obtain ⟨A,ha,hp⟩ := h.grow R hr
  refine ⟨Real.exp (R^2+A+A^2/2),(Real.exp_pos _).le,fun z hz => ?_⟩
  rw [heat,norm_mul,norm_exp]
  apply (mul_le_mul_of_nonneg_left (hp _ hz) (Real.exp_pos _).le).trans
  rw [gauss,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,sq z,mul_re]
  nlinarith [sq_nonneg (A-|z.im|),sq_abs z.im,sq_abs z.re,pow_le_pow_left₀ (abs_nonneg _) hz 2]
theorem integrand_norm (F : ℂ → ℂ) (x : ℝ) (z : ℂ) :
    ‖integrand F x z‖ = ‖heat F z‖ * Real.exp (z.re*x) := by
  simp [integrand,norm_exp]
theorem Moderate.shift (h : Moderate F) (x σ : ℝ) :
    signal F x = verticalInt (integrand F x) σ := by
  obtain ⟨C,hc,hp⟩ := h.heat_bound |σ| (abs_nonneg _)
  apply contour (C := C * Real.exp (|σ| * |x|)) (k := 0)
  · intro z _
    exact (h.heat_diff z).mul (by fun_prop)
  intro z hz
  have ht : |z.re| ≤ |σ| := by
    have ha : z.re ∈ Set.uIcc 0 σ := hz
    rw [Set.uIcc] at ha
    rw [abs_le]
    exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_le.mpr (neg_le_abs _))).trans ha.1,
      ha.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
  simp only [integrand_norm,majorant,pow_zero,one_mul,mul_right_comm C _ (gauss _)]
  exact mul_le_mul (hp z ht)
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right ht (abs_nonneg _))))) (Real.exp_pos _).le
    (mul_nonneg hc (gauss_pos _).le)
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZSignal
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ}
theorem Moderate.slice_int (h : Moderate F) (σ : ℝ) :
    Integrable (fun u : ℝ => heat F (line σ u)) := by
  obtain ⟨C,_,hb⟩ := h.heat_bound |σ| (abs_nonneg _)
  exact (gauss_int.const_mul C).mono'
    (h.heat_diff.continuous.comp (line_cont σ)).aestronglyMeasurable
    (.of_forall fun u => by simpa using hb (line σ u) (by simp))
theorem Moderate.weight_int (h : Moderate F) (σ x : ℝ) :
    Integrable (fun u => integrand F x (line σ u)) := by
  have hc : Continuous (fun u => integrand F x (line σ u)) := by
    have hh := line_cont σ
    exact (h.heat_diff.continuous.comp hh).mul (by fun_prop)
  refine ((h.slice_int σ).norm.mul_const (Real.exp (σ*x))).mono' hc.aestronglyMeasurable ?_
  exact .of_forall fun u => by rw [integrand_norm,line_re]
theorem Moderate.decay (h : Moderate F) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖signal F x‖ ≤ C * Real.exp (-(R*|x|)) := by
  obtain ⟨C,hc,hb⟩ := h.heat_bound |R| (abs_nonneg _)
  refine ⟨C*mass,mul_nonneg hc mass_pos.le,fun x => ?_⟩
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, |σ| = |R| ∧ σ*x = -(R*|x|) := by
    rcases le_total 0 x with hx|hx
    · exact ⟨-R,abs_neg _,by rw [abs_of_nonneg hx,neg_mul]⟩
    exact ⟨R,rfl,by rw [abs_of_nonpos hx,mul_neg,neg_neg]⟩
  rw [h.shift x σ,verticalInt,mass,← integral_const_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((gauss_int.const_mul C).mul_const _) ?_
  filter_upwards with u
  rw [integrand_norm,line_re,he]
  exact mul_le_mul_of_nonneg_right (by simpa using hb (line σ u) (by simp [hs]))
    (Real.exp_pos _).le
theorem signal_deriv (F : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t => integrand F t z) (integrand (advance F) x z) x := by
  convert (((hasDerivAt_id' x).ofReal_comp.const_mul z).cexp.const_mul (heat F z)) using 1
  · rfl
  simp only [integrand,heat,advance,ofReal_one,mul_one]
  ring
theorem Moderate.deriv (h : Moderate F) (x : ℝ) :
    HasDerivAt (signal F) (signal (Packets.advance F) x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t u => integrand F t (line 0 u)) (F':=fun t u => integrand (Packets.advance F) t (line 0 u))
    (x₀:=x) Filter.univ_mem (.of_forall fun t => (h.weight_int 0 t).aestronglyMeasurable)
    (h.weight_int 0 x) (h.advance.weight_int 0 x).aestronglyMeasurable
    ?_ (h.advance.slice_int 0).norm (.of_forall fun u t _ => signal_deriv _ _ _)).2
  exact .of_forall fun u t _ => by simp [integrand_norm]
theorem Moderate.cont (h : Moderate F) : Continuous (signal F) :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZInversion
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped Real FourierTransform
def sectionAt (F : ℂ → ℂ) (σ u : ℝ) := heat F (line σ u)
def twistAt (F : ℂ → ℂ) (σ x : ℝ) := signal F x * E (-(σ*x))
variable {F : ℂ → ℂ}
theorem Moderate.twist_int (h : Moderate F) (σ : ℝ) :
    Integrable (twistAt F σ) := by
  obtain ⟨C,hc,hb⟩ := h.decay (|σ|+1)
  have hm : Continuous (twistAt F σ) := h.cont.mul (by unfold E;fun_prop)
  refine (Quartic.Band.tail_int.const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [twistAt,norm_mul,E_norm]
  apply (mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le).trans
  rw [Quartic.Band.tail,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc
  linarith [neg_le_abs (σ*x),abs_mul σ x]
theorem Moderate.fourier (h : Moderate F) (σ w : ℝ) :
    𝓕 (sectionAt F σ) w = twistAt F σ (-2*π*w) := by
  rw [Real.fourier_eq',twistAt,h.shift _ σ,verticalInt,E,ofReal_exp,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [Real.inner_apply,smul_eq_mul,integrand,sectionAt,mul_assoc (heat F _),← exp_add]
  unfold line
  push_cast
  ring_nf
theorem Moderate.fourier_int (h : Moderate F) (σ : ℝ) : Integrable (𝓕 (sectionAt F σ)) := by
  simp_rw [show 𝓕 (sectionAt F σ) = _ from funext (h.fourier σ)]
  exact (integrable_comp_mul_left_iff _ (by positivity : -2*π ≠ 0)).mpr (h.twist_int σ)
theorem Moderate.inverse (h : Moderate F) (σ v : ℝ) :
    (∫ x, twistAt F σ x * wave (-v) x) = ↑(2*π:ℝ) * sectionAt F σ v := by
  have hc : Continuous (sectionAt F σ) := h.heat_diff.continuous.comp (line_cont σ)
  have he := congrFun (hc.fourierInv_fourier_eq (h.slice_int σ) (h.fourier_int σ)) v
  rw [← he,Real.fourierInv_eq']
  have hh : (∫ w : ℝ, cexp (↑(2*π*inner ℝ w v) * I) • 𝓕 (sectionAt F σ) w) =
      ∫ w : ℝ, twistAt F σ (-2*π*w) * wave (-v) (-2*π*w) := by
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [h.fourier,smul_eq_mul,Real.inner_apply,wave]
    push_cast
    ring_nf
  rw [hh,Measure.integral_comp_mul_left (fun x => twistAt F σ x * wave (-v) x),
    abs_inv,neg_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*π),
    real_smul,ofReal_inv,mul_inv_cancel_left₀ (ofReal_ne_zero.mpr (by positivity))]
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZScalar
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped Real
def scalarRead (f : ℝ → ℂ) (p : ℝ) := ∫ x, f x * liftWave p x
def scalarWrite (g : ℝ → ℂ) (x : ℝ) := ∫ p, g p * liftWave p x
def reflected (f : ℝ → ℂ) (x : ℝ) := f (-x)
variable {F : ℂ → ℂ}
theorem Moderate.scalar (h : Moderate F) (p : ℝ) :
    scalarRead (signal F) p = ↑(2*π:ℝ) * heat F (-line 1 p) := by
  have hh := h.inverse (-1) (-p)
  have he : line (-1) (-p) = -line 1 p := by simp [line,add_comm]
  simpa only [scalarRead,twistAt,sectionAt,neg_neg,neg_mul,one_mul,liftWave,
    he,mul_assoc] using hh
theorem Moderate.reflected_scalar (h : Moderate F) (p : ℝ) :
    scalarRead (reflected (signal F)) p = ↑(2*π:ℝ) * sectionAt F 1 p := by
  rw [scalarRead,← integral_neg_eq_self (fun x => reflected (signal F) x * liftWave p x) volume,
    ← h.inverse]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [reflected,neg_neg,liftWave,twistAt,one_mul,wave,ofReal_neg,mul_assoc,neg_mul,mul_neg]
theorem Moderate.synthesis (h : Moderate F) (x : ℝ) :
    scalarWrite (sectionAt F 1) x = signal F x := by
  rw [h.shift x 1,verticalInt,scalarWrite]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [sectionAt,integrand,liftWave,E,ofReal_exp,wave,← exp_add,line,ofReal_one]
  ring_nf
theorem Moderate.exists (h : Moderate F) (hn : F 0 ≠ 0) :
    ∃ x, signal F x ≠ 0 := by
  by_contra! hh
  have he := h.inverse 0 0
  simp [twistAt,hh,sectionAt,heat,line,hn,Real.pi_ne_zero] at he
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZOuter
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def outer (f : ℝ → ℂ) (z : Pair) := conj (f z.1) * f z.2
def scale (f : ℝ → ℂ) (x : ℝ) := f x * E x
variable {f : ℝ → ℂ}
theorem outer_cont (h : Continuous f) : Continuous (outer f) :=
  (h.comp continuous_fst).star.mul (h.comp continuous_snd)
theorem outer_int (h : Integrable f) : Integrable (outer f) := by
  rw [Measure.volume_eq_prod]
  have hc : Integrable (fun x => conj (f x)) := h.norm.mono'
    h.aestronglyMeasurable.star (.of_forall fun _ => (norm_conj _).le)
  exact hc.mul_prod h
theorem outer_flip (f : ℝ → ℂ) :
    Spectral.flip (outer f) = outer (reflected f) := rfl
theorem outer_load (h : Continuous f) (hi : Integrable (scale f)) : Load (outer f) := by
  refine ⟨(outer_cont h).measurable,?_⟩
  have he : (fun z => ‖outer f z‖ * height z) = fun z => ‖outer (scale f) z‖ := by
    funext z
    simp only [outer,scale,norm_mul,norm_conj,E_norm,Spectral.height,Real.exp_add]
    ring
  rw [he]
  exact (outer_int hi).norm
theorem outer_read (f : ℝ → ℂ) :
    Spectral.read (outer f) = outer (scalarRead f) := by
  funext p
  rw [outer,Spectral.read,Measure.volume_eq_prod,scalarRead,scalarRead,
    ← integral_conj,← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [outer,liftPair,map_mul,mul_mul_mul_comm]
theorem outer_write (f : ℝ → ℂ) (s t : ℝ) :
    synth (outer f) s t = outer (scalarWrite f) (s,t) := by
  rw [outer,synth,Measure.volume_eq_prod,scalarWrite,scalarWrite,
    ← integral_conj,← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [outer,liftPair,map_mul,mul_mul_mul_comm]
theorem Moderate.load {F : ℂ → ℂ} (h : Moderate F) : Load (outer (signal F)) := by
  apply outer_load h.cont
  have he : scale (signal F) = twistAt F (-1) := by
    funext x
    simp [scale,twistAt]
  rw [he]
  exact h.twist_int (-1)
theorem Moderate.load_flip {F : ℂ → ℂ} (h : Moderate F) :
    Load (Spectral.flip (outer (signal F))) := by
  apply outer_load (h.cont.comp continuous_neg)
  unfold scale Function.comp
  simpa only [twistAt,one_mul,neg_neg] using (h.twist_int 1).comp_neg
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZDual
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def invPart (p : Bool) (w : ℂ) := (Edge.factor (Voronoi.arch p) (1/2+w))⁻¹
def initialPart (w : ℂ) := invPart false (-w) * invPart true (-w)
def dualPart (p : Bool) (w : ℂ) := invPart p (-w) * invPart (!p) w
theorem inv_moderate (p : Bool) : Moderate (invPart p) := inverseFactor _
theorem initial_moderate : Moderate initialPart :=
  (inv_moderate false).neg.mul (inv_moderate true).neg
theorem dual_moderate (p : Bool) : Moderate (dualPart p) :=
  (inv_moderate p).neg.mul (inv_moderate (!p))
theorem inv_ne (p : Bool) {w : ℂ} (hw : 0 ≤ w.re) : invPart p w ≠ 0 :=
  inv_ne_zero (Edge.factor_ne _ (by simp;linarith))
theorem initial_ne : initialPart 0 ≠ 0 := by
  rw [initialPart,neg_zero]
  exact mul_ne_zero (inv_ne _ (by simp)) (inv_ne _ (by simp))
theorem nonzero : ∃ x, signal initialPart x ≠ 0 := initial_moderate.exists initial_ne
theorem dual_identity (p : Bool) (w : ℂ) (hw : 0 ≤ w.re) :
    mult p w * heat initialPart (-w) = heat (dualPart p) w := by
  have hh : initialPart (-w) = invPart p w * invPart (!p) w := by
    cases p <;> simp [initialPart,mul_comm]
  have he : mult p w * invPart p w = invPart p (-w) := by
    have ht := Edge.factor_ne (Voronoi.arch p) (s:=1/2+w) (by simp;linarith)
    rw [mult,transform,invPart,invPart,← sub_eq_add_neg,mul_right_comm,
      mul_inv_cancel₀ ht,one_mul]
  rw [heat,heat,hh,neg_sq,dualPart,← he]
  ring
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZMatch
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped Real
def normalized (F : ℂ → ℂ) (z : Pair) :=
  (↑((2*π)^2:ℝ):ℂ) * outer (sectionAt F 1) z
theorem Moderate.normalized_int {F : ℂ → ℂ} (h : Moderate F) : Integrable (normalized F) :=
  (outer_int (h.slice_int 1)).const_mul _
theorem Moderate.read_backward {F : ℂ → ℂ} (h : Moderate F) :
    Spectral.read (Spectral.flip (outer (signal F))) = normalized F := by
  rw [outer_flip,outer_read]
  funext z
  simp only [outer,normalized,h.reflected_scalar,map_mul,conj_ofReal,ofReal_pow]
  ring
theorem read_forward (p : Bool) :
    spectrum (outer (signal initialPart)) p = normalized (dualPart p) := by
  funext z
  rw [Spectral.spectrum,outer_read,outer,initial_moderate.scalar,initial_moderate.scalar,
    symbol,normalized,outer,sectionAt,sectionAt,
    ← dual_identity p _ (by simp),← dual_identity p _ (by simp)]
  simp only [map_mul,conj_ofReal,ofReal_pow]
  ring
theorem modes : Modes (outer (signal initialPart)) := by
  refine ⟨initial_moderate.load,initial_moderate.load_flip,?_,fun p => ?_⟩
  · rw [initial_moderate.read_backward]
    exact initial_moderate.normalized_int
  rw [read_forward]
  exact (dual_moderate p).normalized_int
theorem Moderate.write {F : ℂ → ℂ} (h : Moderate F) (s t : ℝ) :
    jac * synth (normalized F) s t = outer (signal F) (s,t) := by
  have he : synth (normalized F) s t =
      (↑((2*π)^2:ℝ):ℂ) * synth (outer (sectionAt F 1)) s t := by
    simp only [synth,normalized,mul_assoc,integral_const_mul]
  rw [he,jac,inv_mul_cancel_left₀ (ofReal_ne_zero.mpr (by positivity)),outer_write,
    show scalarWrite (sectionAt F 1) = _ from funext h.synthesis]
theorem matched : Matches (fun s t => outer (signal initialPart) (s,t))
    (fun p s t => outer (signal (dualPart p)) (s,t)) := by
  have hh := modes.matches (outer_cont initial_moderate.cont)
  have he : Spectral.image (outer (signal initialPart)) =
      fun p s t => outer (signal (dualPart p)) (s,t) := by
    funext p s t
    rw [Spectral.image,scaleBy,read_forward,(dual_moderate _).write]
  rw [he] at hh
  exact hh
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZJoint
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Part := ℂ → ℂ
def joint (k : ℝ) (F G H : Part) : Test :=
  fun u s t => signal F u * (conj (signal G (s+k*u)) * signal H (t+k*u))
variable {F G H : Part}
theorem shear (u s k : ℝ) :
    |s| ≤ |s+k*u| + |k| * |u| := by
  rw [← abs_mul]
  simpa using abs_sub (s+k*u) (k*u)
theorem joint_fast (h : Moderate F) (g : Moderate G) (j : Moderate H) (k : ℝ) :
    Fast (joint k F G H) := by
  have hc : Continuous (flat (joint k F G H)) := by
    refine (h.cont.comp continuous_fst).mul
      ((g.cont.comp (show Continuous (fun x : GapAnalysis.Triple => x.2.1+k*x.1) by fun_prop)).star.mul
        (j.cont.comp (show Continuous (fun x : GapAnalysis.Triple => x.2.2+k*x.1) by fun_prop)))
  obtain ⟨A,ha,hp⟩ := h.decay (40+80*|k|)
  obtain ⟨B,hb,hq⟩ := g.decay 40
  obtain ⟨C,hc',hr⟩ := j.decay 40
  refine ⟨hc,A*(B*C),by positivity,fun u s t => ?_⟩
  have ht := size_pos u s t
  simp only [joint,norm_mul,norm_conj]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (hp u)
    (mul_le_mul (hq (s+k*u)) (hr (t+k*u)) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)) (pow_nonneg ht.le 40)).trans
  rw [mul_mul_mul_comm B _ C, mul_mul_mul_comm A _ (B*C),mul_assoc (A*_),
    size,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  push_cast
  linarith [shear u s k,shear u t k]
theorem Moderate.path (h : Moderate F) {f : ℝ → ℝ} {a x : ℝ} (hd : HasDerivAt f a x) :
    HasDerivAt (fun t => signal F (f t)) (a * signal (Packets.advance F) (f x)) x := by
  simpa only [Function.comp_def,real_smul] using (h.deriv _).scomp x hd
theorem Moderate.conj_path (h : Moderate F) {f : ℝ → ℝ} {a x : ℝ} (hd : HasDerivAt f a x) :
    HasDerivAt (fun t => conj (signal F (f t))) (a * conj (signal (Packets.advance F) (f x))) x := by
  have hh := (h.path hd).star
  rw [star_mul,mul_comm (star _)] at hh
  rw [show star (a:ℂ) = ↑a from conj_ofReal a] at hh
  exact hh
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZGood
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F G H : Part}
theorem joint_diff (h : Moderate F) (g : Moderate G) (j : Moderate H) (k : ℝ) :
    Differential (joint k F G H)
      (combine 1 k k (joint k (advance F) G H) (joint k F (advance G) H) (joint k F G (advance H)))
      (joint k F (advance G) H) (joint k F G (advance H)) := by
  intro u s t a b c x hu hs ht
  have hd := (h.path hu).mul ((g.conj_path (hs.add (hu.const_mul k))).mul
    (j.path (ht.add (hu.const_mul k))))
  convert hd using 1
  · rfl
  simp only [combine,joint,Pi.add_apply,Pi.mul_apply]
  push_cast
  ring
theorem joint_good (h : Moderate F) (g : Moderate G) (j : Moderate H) (k : ℝ) (m : ℕ) :
    Good m (joint k F G H) := by
  induction m generalizing F G H with
  | zero => exact joint_fast h g j k
  | succ m ih =>
    have h₁ := ih h.advance g j
    have h₂ := ih h g.advance j
    have h₃ := ih h g j.advance
    exact ⟨joint_fast h g j k,_,_,_,joint_diff h g j k,h₁.combine h₂ h₃ _ _ _,h₂,h₃⟩
theorem joint_zero (h : Moderate F) (g : Moderate G) (j : Moderate H) :
    Differential (joint 0 F G H) (joint 0 (advance F) G H)
      (joint 0 F (advance G) H) (joint 0 F G (advance H)) := by
  have he : combine 1 (↑(0:ℝ)) (↑(0:ℝ)) (joint 0 (advance F) G H)
      (joint 0 F (advance G) H) (joint 0 F G (advance H)) = joint 0 (advance F) G H := by
    funext u s t
    simp [combine]
  rw [← he]
  exact @joint_diff F G H h g j 0
def start (F : Part) := joint 0 F initialPart initialPart
def after (F : Part) (p : Bool) := joint 3 F (dualPart p) (dualPart p)
theorem related (F : Part) : Relates (start F) (after F) := by
  intro n r x K hk hv
  have hs : start F r = scaleBy (signal F r)
      (fun s t => outer (signal initialPart) (s,t)) := by
    funext s t
    simp only [start,joint,zero_mul,add_zero,scaleBy,outer]
  have ha (p : Bool) : after F p r = shiftBy (scaleBy (signal F r)
      (fun s t => outer (signal (dualPart p)) (s,t))) (3*r) := rfl
  simp only [hs,ha,layer_shift]
  exact matched.mul (signal F r) n x K hk hv
end
end GLPrime.Eisen.Higher.Packets
end

-- TestFunc.ZDensity
section
namespace GLPrime.Eisen.Higher.Packets
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral GLPrime.Eisen.Higher.GapAnalysis
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped Real
def scalarMass := 2*π*Real.exp 1
def rho (z : ℝ) := scalarMass * ‖signal initialPart z‖^2
def profile := source (start (advance (fun _ => 1)))
theorem mass_pos : 0 < scalarMass := by unfold scalarMass;positivity
theorem rho_nn (z : ℝ) : 0 ≤ rho z := mul_nonneg mass_pos.le (sq_nonneg _)
theorem rho_pos : ∃ z, 0 < rho z := by
  obtain ⟨z,hz⟩ := nonzero
  exact ⟨z,mul_pos mass_pos (pow_pos (norm_pos_iff.mpr hz) _)⟩
theorem rho_cont : Continuous rho := continuous_const.mul (initial_moderate.cont.norm.pow 2)
theorem rho_decay (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, rho x ≤ C * Real.exp (-(R*|x|)) := by
  obtain ⟨A,ha,hb⟩ := initial_moderate.decay (R/2)
  refine ⟨scalarMass*A^2,mul_nonneg mass_pos.le (sq_nonneg _),fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) mass_pos.le).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc]
  push_cast
  ring_nf
theorem one_mass :
    (∫ r : ℝ, -twistAt (advance (fun _ => 1)) (-1) r) = (scalarMass:ℂ) := by
  have he := (Moderate.one.advance).inverse (-1) 0
  simp only [neg_zero,wave,ofReal_zero,zero_mul,exp_zero,mul_one] at he
  rw [integral_neg,he]
  simp [scalarMass,sectionAt,heat,advance,line,ofReal_exp]
theorem density_eq (z : ℝ) : density (profile z) = (rho z:ℂ) := by
  rw [density,rho,ofReal_mul,← one_mass,← integral_mul_const,← normSq_eq_norm_sq,
    ← mul_conj]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [profile,source,start,joint,zero_mul,add_zero,twistAt,neg_mul,one_mul,neg_neg,E]
  ring
end
end GLPrime.Eisen.Higher.Packets
end

-- Paired.Bridge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open GapAnalysis Packets
variable {H : Bool → Joint} {g : Face}
def dualAvg (D : Bool → Joint → Field2) (H : Bool → Joint) : Field2 := fun x t =>
  average (D false (H false) x t) (D true (H false) x t)
    (D false (H true) x t) (D true (H true) x t)
theorem relate_circuit (h : Relates W H) (hw : Valid false W) (hh : ∀ p n, Valid n (H p)) :
    Circuit (diagonal false W) (dualAvg diagonal H) (remainder false W) (dualAvg remainder H) := by
  intro x t
  have he := duality h hw.admissible (fun p => (hh p false).admissible)
    false x t (hw x _) (fun n p => hh p n _ _)
  simp only [Bool.not_false,break_up hw,break_up (hh _ _),average] at he
  unfold dualAvg average
  linear_combination he
theorem divide {f : ℝ → ℂ} (h : Expansion (fun x => constant*f x)) :
    Expansion f := by
  obtain ⟨L,A,C,hC,h⟩ := h
  refine ⟨L/constant,A/constant,C/‖constant‖,by positivity,fun x hx => ?_⟩
  have hu : f x - E (-(x/3)) * (A/constant) - L/constant =
      (constant*f x - E (-(x/3))*A - L)/constant := by
    have h₀ := constant_ne (Λ:=Λ)
    field_simp
  dsimp only
  rw [hu,norm_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h x hx) (norm_nonneg _)
def Reduction : Prop := ∀ {W : Joint}, Good 11 W → ∀ n, changes (remainder n W)
theorem derive (hr : Reduction) (h : Relates W H)
    (hw : Good 11 W) (hh : ∀ p, Good 11 (H p))
    (hp : ∃ C, Profile W g loss loss C) :
    Expansion (principal g) := by
  obtain ⟨C,hp⟩ := hp
  have hv (p n : Bool) := (hh p).fast.valid n
  have hm (p n : Bool) : HasMain loss loss (diagonal n (H p)) :=
    diagonal_has n (hv p n) (hh p).partner.profile
  apply divide
  apply Moves.expansion
  exact transfer_moves (relate_circuit h (hw.fast.valid _) hv) (diagonal_main hp (hw.fast.valid _))
    (HasMain.avg (hm false false) (hm false true) (hm true false) (hm true true))
    (hr hw false) (changes.avg (hr (hh false) false) (hr (hh false) true)
      (hr (hh true) false) (hr (hh true) true))
def smoothed (x : ℝ) := ∑' p, onlyRays (fun a => Weyl.factor a *
  ((Real.exp (-modShift a):ℂ) * (rho (x-rayShift a):ℂ))) p
theorem two_terms (h : Reduction) : Expansion smoothed := by
  have he : principal profile = smoothed := by
    funext x
    simp only [principal,onlyRays,lead,density_eq,smoothed]
  rw [← he]
  have hw := joint_good Moderate.one initial_moderate initial_moderate 0 11
  exact derive h (related _) hw (fun p => joint_good Moderate.one (dual_moderate p)
    (dual_moderate p) 3 11) (hw.initial
      (joint_zero Moderate.one initial_moderate initial_moderate)
      (joint_fast Moderate.one.advance initial_moderate initial_moderate 0)).profile
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Split
section
namespace GLPrime.BasePairedSplit
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BasePairedSplit
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
abbrev PartLevel := Residual.Smooth level
lemma prime_to (n : ℕ) : n.Coprime level ↔ n.Coprime base :=
  Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _
def pick (g : ℕ) : PartLevel :=
  if hg : g ≠ 0 then (Residual.factor_exists level hg).choose
  else ⟨1,Nat.mem_factoredNumbers'.mpr (fun p hp hd => (hp.not_dvd_one hd).elim)⟩
lemma pick_spec (hg : g ≠ 0) : Exact g (pick g) := by
  rw [pick,dif_pos hg]
  exact (Residual.factor_exists level hg).choose_spec
def select (neg : Bool) (p : Point) := pick (gap neg (tail p).1 (tail p).2)
def piece (neg : Bool) (W : Joint) (x u : ℝ) (i : PartLevel) (p : Point) :=
  if Exact (gap neg (tail p).1 (tail p).2) i then bundle neg (off neg W x u) p else 0
theorem pieces (hw : Valid neg W) (x t : ℝ) :
    HasSum (fun i => ∑' p, piece neg W x (t-Real.log level) i p) (remainder neg W x t) := by
  refine ((bundled (off_sum (hw x (t-Real.log level))) neg).hasSum.tsum_fiberwise
    (select neg)).congr_fun fun i => ?_
  rw [GLPrime.BasePairedSplit.tsum_subtypeBase]
  refine tsum_congr ?_
  rintro ⟨b,c,d,j,m,n⟩
  by_cases hg : gap neg m n = 0
  · simp [piece,Set.indicator,bundle,off,hg]
  have he : Exact (gap neg m n) i ↔ pick (gap neg m n) = i :=
    ⟨fun he => (pick_spec hg).unique he,fun he => he ▸ pick_spec hg⟩
  simp [piece,Set.indicator,select,tail,he]
def flip (neg : Bool) (i : PartLevel) : Point → Point
  | (b,c,d,j,m,n) => if j ∈ (gap neg m n/i.val).divisors then
      (c,b,d,gap neg m n/i.val/j,m,n) else (b,c,d,j,m,n)
theorem involutive (neg : Bool) (i : PartLevel) : Function.Involutive (flip neg i) := by
  rintro ⟨b,c,d,j,m,n⟩
  by_cases h : j ∈ (gap neg m n/i.val).divisors
  · simp only [flip,ite_eq_left h,ite_eq_left (complement_mem h),complement_twice h]
  simp only [flip,ite_eq_right h]
def exchangeAt (neg : Bool) (i : PartLevel) : Point ≃ Point := (involutive neg i).toPerm
end GLPrime.Eisen.Higher.Paired
end
end

end Ogp01AnglesTypicalProof
