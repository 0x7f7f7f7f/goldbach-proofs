import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Ported to v4.36, reorganized, adjusted proofs and connected to
the requested formulation. Based on Ali Uyar, Sidon-analyticity dichotomy.
https://github.com/aliuyar1234/sidon-analyticity-dichotomy-lean4
705242c2093cb2e0c62b53cd6669be971d4fde33
Includes the Sidon library by Mark Lewko, Apache-2.0, with adaptations by Ali Uyar.
https://github.com/mrklwk/sidon-decomposition
da9acc7e8752b9d75def28d6ed71bece592f771b
The adapted bundle is licensed under Apache-2.0. Uyar's notice follows.

MIT License

Copyright (c) 2026 Ali Uyar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Dichotomy.Circle
section
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Green411

abbrev T := AddCircle (1 : ℝ)
abbrev H : Measure T := AddCircle.haarAddCircle

def χ (n : ℤ) (x : T) : ℂ := fourier n x

lemma cont_χ (n : ℤ) : Continuous (χ n) := (fourier n).continuous

@[simp] lemma norm_χ (n : ℤ) (x : T) : ‖χ n x‖ = 1 := Circle.norm_coe _
@[simp] lemma χ_zero (x : T) : χ 0 x = 1 := fourier_zero
@[simp] lemma χ_at_zero (n : ℤ) : χ n 0 = 1 := fourier_eval_zero n
@[simp] lemma χ_neg (n : ℤ) (x : T) : χ (-n) x = conj (χ n x) := fourier_neg
lemma χ_add (n m : ℤ) (x : T) : χ (n+m) x = χ n x * χ m x := fourier_add
lemma χ_sub (n m : ℤ) (x : T) : χ (n-m) x = χ n x * conj (χ m x) := by rw [sub_eq_add_neg,χ_add,χ_neg]
lemma χ_mul (n m : ℤ) (x : T) : χ (n*m) x = χ n (m • x) := by
  simp only [χ, fourier_apply, mul_smul]
lemma χ_plus (n : ℤ) (x y : T) : χ n (x+y) = χ n x * χ n y := by
  simp only [χ, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
@[simp] lemma χ_opp (n : ℤ) (x : T) : χ n (-x) = conj (χ n x) := by
  rw [← χ_neg]
  simp only [χ, fourier_apply, smul_neg, neg_smul]
lemma χ_minus (n : ℤ) (x y : T) : χ n (x-y) = χ n x * conj (χ n y) := by
  rw [sub_eq_add_neg, χ_plus, χ_opp]
@[simp] lemma χ_conj (n : ℤ) (x : T) : χ n x * conj (χ n x) = 1 := by
  rw [← χ_sub, sub_self, χ_zero]
@[simp] lemma conj_χ (n : ℤ) (x : T) : conj (χ n x) * χ n x = 1 := by
  rw [mul_comm, χ_conj]
lemma χ_real (n : ℤ) (x : ℝ) :
    χ n (x : T) = Complex.exp (2 * Real.pi * Complex.I * n * x) := by
  simpa only [χ, Complex.ofReal_one, div_one] using (fourier_coe_apply (T := 1) (n := n) (x := x))

lemma re_χ_le (n : ℤ) (x : T) : |(χ n x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_χ _ _)

lemma int_cont {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup V] {f : X → V} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma int_char (n : ℤ) : (∫ x, χ n x ∂H) = if n = 0 then 1 else 0 := by
  have he := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, eq_comm, χ, H] using he

lemma orthog (n m : ℤ) :
    (∫ x, χ n x * conj (χ m x) ∂H) = if n = m then 1 else 0 := by
  simp_rw [← χ_sub, int_char, sub_eq_zero]

lemma int_fourier {f : T → ℂ} (n : ℤ) :
    fourierCoeff f n = ∫ x, χ (-n) x * f x ∂H := by
  simp only [fourierCoeff, smul_eq_mul, χ, H]

lemma surj_mult {n : ℤ} (hne : n ≠ 0) : Function.Surjective (fun x : T => n • x) :=
  DivisibleBy.surjective_smul T ℤ hne

section Haar
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {μ : Measure G} {ν : Measure K} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma int_surjection (μ : Measure G) (ν : Measure K)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    {b : G → K} (hb : Continuous b) (hadd : ∀ x y, b (x+y) = b x + b y)
    (hs : Function.Surjective b) {f : K → V} (hf : Continuous f) :
    (∫ x, f (b x) ∂μ) = ∫ y, f y ∂ν := by
  have h (z : K) : (∫ x, f (b x + z) ∂μ) = ∫ x, f (b x) ∂μ := by
    obtain ⟨w,rfl⟩ := hs z
    simp_rw [← hadd]
    exact integral_add_right_eq_self (μ := μ) (fun x => f (b x)) w
  have h' (x : G) : (∫ z, f (b x + z) ∂ν) = ∫ z, f z ∂ν := by
    simp_rw [add_comm (b x)]
    exact integral_add_right_eq_self (μ := ν) f (b x)
  have he : (∫ z, ∫ x, f (b x + z) ∂μ ∂ν) = ∫ x, ∫ z, f (b x + z) ∂ν ∂μ :=
    integral_integral_swap (int_cont (show Continuous
      (Function.uncurry (fun z x => f (b x + z))) from
        hf.comp ((hb.comp continuous_snd).add continuous_fst)))
  simpa only [h, h', integral_const, probReal_univ, one_smul] using he
end Haar

lemma int_mult {n : ℤ} (hne : n ≠ 0) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : T → V} (hf : Continuous f) : (∫ x, f (n • x) ∂H) = ∫ x, f x ∂H :=
  int_surjection H H (continuous_zsmul n) (fun x y => smul_add n x y) (surj_mult hne) hf

def poly (s : Finset ℤ) (c : ℤ → ℂ) (x : T) := ∑ n ∈ s, c n * χ n x

lemma cont_poly (s : Finset ℤ) (c : ℤ → ℂ) : Continuous (poly s c) :=
  continuous_finsetSum s fun i _ => continuous_const.mul (cont_χ i)

lemma max_poly (s : Finset ℤ) (c : ℤ → ℂ) :
    ∃ x : T, ∀ y, ‖poly s c y‖ ≤ ‖poly s c x‖ := by
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (cont_poly s c).norm.continuousOn
  exact ⟨x, fun y => h (Set.mem_univ y)⟩

def Sid (E : Set ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E →
    ∀ c : ℤ → ℂ, ∃ x : T, ∑ n ∈ s, ‖c n‖ ≤ C * ‖poly s c x‖

def TestBound (E : Set ℤ) (v : ℤ → ℂ) (M : ℝ) : Prop :=
  ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E → ∀ (c : ℤ → ℂ) (b : ℝ), 0 ≤ b →
    (∀ x, ‖poly s c x‖ ≤ b) → ‖∑ n ∈ s, c n * v n‖ ≤ M * b

def Operates (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ u : ℤ → ℝ, (∃ f : T → ℂ, Integrable f H ∧ ∀ n ∈ E, fourierCoeff f n = u n) →
    ∃ g : T → ℂ, Integrable g H ∧ ∀ n ∈ E, fourierCoeff g n = F (u n)

lemma bound_coeff {E : Set ℤ} {g : T → ℂ} (hg : Integrable g H) {v : ℤ → ℂ}
    (hv : ∀ n ∈ E, fourierCoeff g n = v n) : TestBound E v (∫ x, ‖g x‖ ∂H) := by
  intro s hs c b hb h
  have he : (∑ n ∈ s, c n * v n) = ∫ x, g x * poly s c (-x) ∂H := by
    simp only [poly, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i hi
      rw [← hv i (hs hi), int_fourier, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [χ_opp, χ_neg]
      ring
    · intro i _
      have hfi := (hg.fourier_smul (-i)).const_mul (c i)
      convert hfi using 1
      funext x
      change g x * (c i * χ i (-x)) = c i * (χ (-i) x * g x)
      rw [χ_opp, χ_neg]
      ring
  rw [he, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hg.norm.mul_const b)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

end Green411
end
end

-- Dichotomy.Tests
section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

variable {E : Set ℤ} {v u : ℤ → ℂ} {M N : ℝ}

lemma poly_bound (s : Finset ℤ) (c : ℤ → ℂ) (x : T) :
    ‖poly s c x‖ ≤ ∑ n ∈ s, ‖c n‖ := by
  simpa only [poly, norm_mul, norm_χ, mul_one] using
    (norm_sum_le s (fun n => c n * χ n x))

lemma poly_translate (s : Finset ℤ) (c : ℤ → ℂ) (x y : T) :
    poly s (fun n => c n * χ n x) y = poly s c (x+y) := by
  simp only [poly, χ_plus, mul_assoc]

lemma TestBound.congr (h : TestBound E v M) (hu : ∀ i ∈ E, v i = u i) :
    TestBound E u M := by
  intro s hs c b hb hc
  rw [sum_congr (s₂ := s) (g := fun n => c n * v n) rfl
    (fun n hn => congrArg (c n * ·) (hu n (hs hn)).symm)]
  exact h s hs c b hb hc

lemma TestBound.mono (h : TestBound E v M) (hm : M ≤ N) : TestBound E v N := by
  intro s hs c b hb hc
  exact (h s hs c b hb hc).trans (mul_le_mul_of_nonneg_right hm hb)

lemma TestBound.restrict (h : TestBound E v M) {E' : Set ℤ} (he : E' ⊆ E) :
    TestBound E' v M := fun s hs => h s (hs.trans he)

lemma TestBound.pointwise (h : TestBound E v M) {n : ℤ} (hn : n ∈ E) : ‖v n‖ ≤ M := by
  have ht := h {n} (by simpa) (fun _ => 1) 1 zero_le_one (by intro x; simp [poly])
  simpa using ht

lemma TestBound.shift (h : TestBound E v M) (s : Finset ℤ) (hs : (s : Set ℤ) ⊆ E)
    (c : ℤ → ℂ) (b : ℝ) (hb : 0 ≤ b) (hc : ∀ x, ‖poly s c x‖ ≤ b) (x : T) :
    ‖poly s (fun n => c n * v n) x‖ ≤ M * b := by
  have ht := h s hs (fun n => c n * χ n x) b hb fun y => by
    rw [poly_translate]; exact hc _
  unfold poly
  simpa only [mul_right_comm (c _) (χ _ _)] using ht

lemma TestBound.one (E : Set ℤ) : TestBound E (fun _ => 1) 1 := by
  intro s _ c b _ hc
  simpa [poly] using hc 0

lemma TestBound.character (x : T) : TestBound E (fun n => χ n x) 1 := by
  intro s _ c b _ hc
  simpa only [one_mul, poly] using hc x

lemma TestBound.zero (E : Set ℤ) : TestBound E (fun _ => 0) 0 := by
  intro s _ c b _ _
  simp

lemma TestBound.add (h : TestBound E v M) (h' : TestBound E u N) :
    TestBound E (fun i => v i + u i) (M+N) := by
  intro s hs c b hb hc
  simp only [mul_add, sum_add_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h s hs c b hb hc) (h' s hs c b hb hc))

lemma TestBound.scaled (h : TestBound E v M) (a : ℂ) :
    TestBound E (fun i => a * v i) (‖a‖ * M) := by
  intro s hs c b hb hc
  simp_rw [mul_left_comm (c _) a, ← Finset.mul_sum, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs c b hb hc) (norm_nonneg _)

lemma TestBound.mul (h : TestBound E v M) (h' : TestBound E u N) (hm : 0 ≤ M) :
    TestBound E (fun i => v i * u i) (M*N) := by
  intro s hs c b hb hc
  have ht := h' s hs (fun i => c i * v i) (M*b) (mul_nonneg hm hb) (h.shift s hs c b hb hc)
  simpa only [mul_assoc, mul_comm N M, mul_left_comm N M] using ht

lemma TestBound.pow (h : TestBound E v M) (hm : 0 ≤ M) (k : ℕ) :
    TestBound E (fun i => v i ^ k) (M^k) := by
  induction k with
  | zero => simpa only [pow_zero] using TestBound.one E
  | succ k ih => simpa only [pow_succ] using ih.mul h (pow_nonneg hm k)

lemma TestBound.fin_sum {α : Type*} (s : Finset α) {v : α → ℤ → ℂ} {b : α → ℝ}
    (hv : ∀ i ∈ s, TestBound E (v i) (b i)) :
    TestBound E (fun n => ∑ i ∈ s, v i n) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TestBound.zero E
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hv a (mem_insert_self _ _)).add (ih fun i hi => hv i (mem_insert_of_mem hi))

lemma TestBound.limit {α : Type*} {l : Filter α} [l.NeBot]
    {v' : α → ℤ → ℂ} {M' : α → ℝ} (hv : ∀ i, TestBound E (v' i) (M' i))
    (hv' : ∀ n : ℤ, Tendsto (fun i => v' i n) l (𝓝 (v n))) (hM : Tendsto M' l (𝓝 M)) :
    TestBound E v M := by
  intro s hs c b hb hc
  have ht := tendsto_finsetSum s (fun i _ => (hv' i).const_mul (c i))
  exact le_of_tendsto_of_tendsto' ht.norm (hM.mul_const b) (fun i => hv i s hs c b hb hc)

lemma TestBound.exponential (h : TestBound E v M) (hM : 0 ≤ M) :
    TestBound E (fun i => Complex.exp (v i)) (Real.exp M) := by
  let v' (k : ℕ) (i : ℤ) := v i ^ k / (k.factorial : ℂ)
  let d (k : ℕ) := M ^ k / (k.factorial : ℝ)
  have he (k : ℕ) : TestBound E (v' k) (d k) := by
    have hh := (h.pow hM k).scaled (k.factorial : ℂ)⁻¹
    simpa [v', d, div_eq_mul_inv, mul_comm] using hh
  apply TestBound.limit (l := atTop) (v' := fun k i => ∑ j ∈ range k, v' j i)
    (M' := fun k => ∑ j ∈ range k, d j)
  · exact fun k => TestBound.fin_sum _ fun j _ => he j
  · intro n
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (v n)).tendsto_sum_nat
  · rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp M).tendsto_sum_nat

lemma TestBound.real_char (x r : T) :
    TestBound E (fun n => (((χ n x * χ 1 r).re : ℝ) : ℂ)) 1 := by
  have h1 := (TestBound.character (E := E) x).scaled (χ 1 r / 2)
  have h2 := (TestBound.character (E := E) (-x)).scaled (conj (χ 1 r) / 2)
  have hnorm : ‖χ 1 r / 2‖*1 + ‖conj (χ 1 r) / 2‖*1 = (1:ℝ) := by
    norm_num [norm_div]
  have h := h1.add h2
  rw [hnorm] at h
  apply h.congr
  intro n _
  rw [Complex.re_eq_add_conj, χ_opp, map_mul]
  ring

lemma TestBound.sin_shift {w : ℤ → ℝ} (h : TestBound E (fun n => (w n : ℂ)) 1)
    (s : ℝ) : TestBound E (fun n => ((Real.sin (w n + s) : ℝ) : ℂ)) (Real.exp 1) := by
  have h1 := (h.scaled Complex.I)
  have h2 := (h.scaled (-Complex.I))
  simp only [norm_neg, Complex.norm_I, mul_one] at h1 h2
  have hp := (h1.exponential zero_le_one).scaled ((Complex.exp (s * Complex.I) / (2 * Complex.I)))
  have hn := (h2.exponential zero_le_one).scaled (-(Complex.exp ((-s : ℝ) * Complex.I) / (2 * Complex.I)))
  have hh := hp.add hn
  have hnorm : ‖Complex.exp (s * Complex.I) / (2 * Complex.I)‖ * Real.exp 1 +
      ‖-(Complex.exp ((-s : ℝ) * Complex.I) / (2 * Complex.I))‖ * Real.exp 1 = Real.exp 1 := by
    rw [norm_neg, norm_div, norm_div, norm_mul, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
    ring
  rw [hnorm] at hh
  apply hh.congr
  intro n _
  rw [Complex.ofReal_sin, Complex.ofReal_add]
  unfold Complex.sin
  rw [Complex.ofReal_neg]
  simp only [add_mul, neg_mul, neg_add, Complex.exp_add, div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring_nf

end Green411
end
end

-- Dichotomy.Cutoff
section
noncomputable section
open Finset MeasureTheory Filter
open scoped ComplexConjugate BigOperators
namespace Green411

variable {α : Type*}

def trig (s : Finset α) (m : α → ℤ) (c : α → ℂ) (x : T) : ℂ :=
  ∑ i ∈ s, c i * χ (m i) x

lemma cont_trig (s : Finset α) (m : α → ℤ) (c : α → ℂ) :
    Continuous (trig s m c) :=
  continuous_finsetSum s fun i _ => continuous_const.mul (cont_χ (m i))

lemma coeff_trig (s : Finset α) (m : α → ℤ) (c : α → ℂ) (n : ℤ) :
    fourierCoeff (trig s m c) n = ∑ i ∈ s, if m i = n then c i else 0 := by
  rw [int_fourier]
  simp only [trig, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => int_cont (by have fχ := cont_χ; fun_prop))]
  apply sum_congr rfl
  intro i _
  simp_rw [χ_neg, mul_comm (conj (χ n _)), mul_assoc, integral_const_mul, orthog]
  split <;> simp_all

lemma extend_poly {A B : Finset ℤ} (h : A ⊆ B) (c : ℤ → ℂ) :
    poly A c = poly B (fun n => if n ∈ A then c n else 0) := by
  funext x
  simp [poly,ite_mul,sum_ite_mem,inter_eq_right.mpr h]

lemma coeff_poly (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (poly s c) n = if n ∈ s then c n else 0 := by
  change fourierCoeff (trig s id c) n = _
  simpa using coeff_trig s id c n

lemma TestBound.indexed {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ} (h : TestBound E v M)
    (s : Finset α) (m : α → ℤ) (hm : ∀ i ∈ s, m i ∈ E)
    (c : α → ℂ) (b : ℝ) (hb : 0 ≤ b) (hc : ∀ x, ‖trig s m c x‖ ≤ b) :
    ‖∑ i ∈ s, c i * v (m i)‖ ≤ M * b := by
  let d (n : ℤ) := ∑ i ∈ s with m i = n, c i
  have he (f : ℤ → ℂ) : (∑ n ∈ s.image m, d n * f n) = ∑ i ∈ s, c i * f (m i) := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := s) (g := m)
      (t := s.image m) (fun i hi => mem_image_of_mem m hi) (fun i => c i * f (m i)))
    apply sum_congr rfl
    intro n _
    rw [show d n = _ from rfl, Finset.sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [← he v]
  refine h _ ?_ _ b hb ?_
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact hm i hi
  · intro x
    unfold poly
    rw [he (fun n => χ n x)]
    exact hc x

def sgn (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

lemma sgn_mul (z : ℂ) : sgn z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sgn, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀]
  simpa using hz

lemma sgn_bound (z : ℂ) : ‖sgn z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [sgn,hz]
  simp [sgn, div_self (norm_ne_zero_iff.mpr hz)]

lemma sgn_measurable : Measurable sgn :=
  (continuous_star.measurable : Measurable (fun z : ℂ => conj z)).div
    (Complex.measurable_ofReal.comp measurable_norm)

lemma TestBound.integral {v : ℤ → ℂ} {M : ℝ} (h : TestBound Set.univ v M)
    (s : Finset α) (m : α → ℤ) (c : α → ℂ) :
    (∫ x, ‖trig s m (fun i => c i * v (m i)) x‖ ∂H) ≤ M * ∫ x, ‖trig s m c x‖ ∂H := by
  let P := trig s m (fun i => c i * v (m i))
  let z (x : T) := sgn (P x)
  let d (i : α) := (∫ x, z x * (c i * χ (m i) x) ∂H)
  have hz : AEStronglyMeasurable z H :=
    (sgn_measurable.comp (cont_trig s m _).measurable).aestronglyMeasurable
  have hi (i : α) : Integrable (fun x => z x * (c i * χ (m i) x)) H :=
    (int_cont (continuous_const.mul (cont_χ _))).bdd_mul hz
      (Eventually.of_forall fun x => sgn_bound (P x))
  have he (u : α → ℂ) : (∑ i ∈ s, d i * u i) =
      ∫ x, z x * trig s m (fun i => c i * u i) x ∂H := by
    simp only [d, ← integral_mul_const]
    rw [← integral_finsetSum _ (fun i _ => (hi i).mul_const (u i))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [trig, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have ht (y : T) : ‖trig s m d y‖ ≤ ∫ x, ‖trig s m c x‖ ∂H := by
    unfold trig
    rw [he (fun i => χ (m i) y)]
    have heq : (∫ x, ‖trig s m c (y+x)‖ ∂H) = ∫ x, ‖trig s m c x‖ ∂H :=
      integral_add_left_eq_self (μ := H) (fun x => ‖trig s m c x‖) y
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ heq.le)
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (int_cont (((cont_trig s m c).comp (continuous_const.add continuous_id)).norm))
    filter_upwards with x
    have hh : trig s m (fun i => c i * χ (m i) y) x = trig s m c (y+x) := by
      simp only [trig, χ_plus, mul_assoc]
    rw [hh, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (sgn_bound _)
  have hu := h.indexed s m (fun _ _ => trivial) d _ (integral_nonneg (fun _ => norm_nonneg _)) ht
  rw [he (fun i => v (m i))] at hu
  change ‖∫ x, sgn (P x) * P x ∂H‖ ≤ _ at hu
  simp_rw [sgn_mul, integral_complex_ofReal, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ∫ x, ‖P x‖ ∂H from integral_nonneg (fun _ => norm_nonneg _))] at hu
  exact hu

def raw (s : Finset ℤ) (x : T) : ℂ := ∑ n ∈ s, χ n x

lemma cont_raw (s : Finset ℤ) : Continuous (raw s) :=
  continuous_finsetSum s fun i _ => cont_χ i

lemma raw_square (s : Finset ℤ) : (∫ x, ‖raw s x‖^2 ∂H) = (s.card : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', raw, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fχ := cont_χ; have fr := cont_raw; fun_prop))]
  refine Eq.trans (b := ∑ _ ∈ s, (1:ℂ)) ?_ (by simp)
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fχ := cont_χ; have fr := cont_raw; fun_prop))]
  simp [orthog, hi]

def box (N : ℕ) := Finset.Icc (-(N:ℤ)) N

lemma box_card (N : ℕ) : (box N).card = 2*N+1 := by
  rw [box, Int.card_Icc]
  omega

lemma subset_box (s : Finset ℤ) : ∃ N, s ⊆ box N := by
  obtain ⟨m,hm⟩ := (s.image Int.natAbs).exists_le
  use m
  intro n hn
  have := hm _ (mem_image_of_mem Int.natAbs hn)
  rw [box, mem_Icc]
  omega

lemma raw_pair (s t : Finset ℤ) (x : T) :
    trig (s ×ˢ t) (fun z => z.1-z.2) (fun _ => 1) x = raw s x * conj (raw t x) := by
  simp only [trig, raw, sum_product, χ_sub, one_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact sum_comm

lemma raw_pair_bound (N : ℕ) :
    (∫ x, ‖trig (box N ×ˢ box (2*N)) (fun z => z.1-z.2) (fun _ => 1) x‖ ∂H) ≤
      2 * (box N).card := by
  let A := box N
  let B := box (2*N)
  have he (x : T) : ‖raw A x * conj (raw B x)‖ ≤ (‖raw A x‖^2 + ‖raw B x‖^2) / 2 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖raw A x‖ - ‖raw B x‖)]
  have hi := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => ‖raw A x * conj (raw B x)‖) by have fχ := cont_χ; have fr := cont_raw; fun_prop))
    (int_cont (show Continuous (fun x => (‖raw A x‖^2 + ‖raw B x‖^2) / 2) by have fχ := cont_χ; have fr := cont_raw; fun_prop)) he
  rw [integral_div, integral_add (int_cont (by have fχ := cont_χ; have fr := cont_raw; fun_prop)) (int_cont (by have fχ := cont_χ; have fr := cont_raw; fun_prop)),
    raw_square, raw_square] at hi
  simp_rw [raw_pair]
  refine hi.trans ?_
  simp only [A,B,box_card]
  push_cast
  linarith

end Green411
end
end

-- Dichotomy.Averages
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

section Compact
variable {X Y V : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    {μ : Measure Y} [IsFiniteMeasure μ]

lemma cont_avg {f : X → Y → V} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

variable [IsProbabilityMeasure μ]

lemma int_positive {f : Y → ℝ} (hf : Continuous f) (hp : ∀ y, 0 < f y) :
    0 < ∫ y, f y ∂μ := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have hh := integral_mono (μ := μ) (integrable_const (f y)) (int_cont hf)
    (fun z => hy (Set.mem_univ z))
  exact lt_of_lt_of_le (hp y) (by simpa using hh)

lemma avg_le_of_le {f : Y → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ y, f y ≤ c) :
    (∫ y, f y ∂μ) ≤ c := by
  simpa using integral_mono (μ := μ) (int_cont hf) (integrable_const c) h

lemma exists_le_avg [Nonempty Y] {f : Y → ℝ} (hf : Continuous f) :
    ∃ y, f y ≤ ∫ z, f z ∂μ := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  use y
  simpa using integral_mono (μ := μ) (integrable_const (f y)) (int_cont hf)
    (fun z => hy (Set.mem_univ z))

lemma avg_log_le {f : Y → ℝ} (hf : Continuous f) (hp : ∀ y, 0 < f y) {a : ℝ}
    (h : (∫ y, f y ∂μ) ≤ a) : (∫ y, log (f y) ∂μ) ≤ log a := by
  have ha := (int_positive hf hp).trans_le h
  have he (y : Y) : log (f y) ≤ f y / a - 1 + log a := by
    have hh := log_le_sub_one_of_pos (div_pos (hp y) ha)
    rw [log_div (hp y).ne' ha.ne'] at hh
    linarith
  have ih := integral_mono (μ := μ) (int_cont (hf.log (fun y => (hp y).ne')))
    (int_cont (show Continuous (fun y => f y / a - 1 + log a) by fun_prop)) he
  rw [integral_add (int_cont (by fun_prop)) (integrable_const _),
    integral_sub (int_cont (by fun_prop)) (integrable_const _), integral_div] at ih
  simp only [integral_const,probReal_univ,one_smul] at ih
  linarith only [ih,(div_le_one ha).mpr h]

lemma exp_tangent (a b : ℝ) : exp a * (b-a+1) ≤ exp b := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le).trans_eq ?_
  rw [← exp_add, add_sub_cancel]

omit [IsProbabilityMeasure μ] in
lemma exp_avg_le {f h : Y → ℝ} (hf : Continuous f) (hc : Continuous h) (hn : ∀ y, 0 ≤ h y)
    (hm : (∫ y, h y ∂μ) = 1) {B : ℝ} (hb : ∀ y, h y ≤ B) :
    exp (∫ y, h y * f y ∂μ) ≤ B * (∫ y, exp (f y) ∂μ) := by
  let c := ∫ y, h y * f y ∂μ
  have he (y : Y) : exp c * (h y * f y + h y * (1-c)) ≤ B * exp (f y) := by
    calc
      _ = h y * (exp c * (f y - c + 1)) := by ring
      _ ≤ h y * exp (f y) := mul_le_mul_of_nonneg_left (exp_tangent _ _) (hn _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le
  have ih := integral_mono (μ := μ)
    (int_cont (show Continuous (fun y => exp c * (h y * f y + h y * (1-c))) by fun_prop))
    (int_cont (show Continuous (fun y => B * exp (f y)) by fun_prop)) he
  rw [integral_const_mul, integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_mul_const,hm,integral_const_mul] at ih
  change exp c * (c + 1 * (1-c)) ≤ _ at ih
  simpa only [one_mul, add_sub_cancel, mul_one] using ih
end Compact

def cosi (n : ℤ) (x : T) := (χ n x).re
def sini (n : ℤ) (x : T) := (χ n x).im
lemma cont_cosi (n : ℤ) : Continuous (cosi n) := Complex.continuous_re.comp (cont_χ _)
lemma cont_sini (n : ℤ) : Continuous (sini n) := Complex.continuous_im.comp (cont_χ _)

lemma cosi_bound (n : ℤ) (x : T) : |cosi n x| ≤ 1 := re_χ_le n x
lemma cosi_le (n : ℤ) (x : T) : cosi n x ≤ 1 := (abs_le.mp (cosi_bound n x)).2
lemma neg_le_cosi (n : ℤ) (x : T) : -1 ≤ cosi n x := (abs_le.mp (cosi_bound n x)).1
lemma cosi_sub (n : ℤ) (u v : T) :
    cosi n (u-v) = cosi n u * cosi n v + sini n u * sini n v := by
  simp [cosi,sini,χ_minus,Complex.mul_re]
lemma cosi_add (n : ℤ) (u v : T) :
    cosi n (u+v) = cosi n u * cosi n v - sini n u * sini n v := by
  simp [cosi,sini,χ_plus,Complex.mul_re]
lemma cosi_prod (n m : ℤ) (x : T) :
    cosi n x * cosi m x = (cosi (n+m) x + cosi (n-m) x) / 2 := by
  simp [cosi,χ_add,χ_sub,Complex.mul_re]

lemma int_re {f : T → ℂ} (hf : Continuous f) :
    (∫ x, (f x).re ∂H) = (∫ x, f x ∂H).re := integral_re (int_cont hf)

lemma int_cosi {n : ℤ} (hn : n ≠ 0) : (∫ x, cosi n x ∂H) = 0 := by
  unfold cosi
  rw [int_re (cont_χ _), int_char, ite_eq_right hn, Complex.zero_re]

def moment (w : T → ℝ) (n : ℤ) := ∫ x, w x * cosi n x ∂H

structure Law where
  f : T → ℝ
  cont : Continuous f
  nn : ∀ x, 0 ≤ f x
  mass : (∫ x, f x ∂H) = 1



def Law.cf (μ : Law) (n : ℤ) := ∫ x, (μ.f x : ℂ) * χ n x ∂H

lemma Law.cf_re (μ : Law) (n : ℤ) : (μ.cf n).re = moment μ.f n := by
  rw [Law.cf, ← int_re (by have fχ := cont_χ; have fc := cont_cosi; have fm := μ.cont; fun_prop)]
  simp [moment,cosi]

lemma Law.moment_le (μ : Law) (n : ℤ) : moment μ.f n ≤ 1 := by
  unfold moment
  refine le_trans ?_ μ.mass.le
  exact integral_mono (int_cont (by have fχ := cont_χ; have fc := cont_cosi; have fm := μ.cont; fun_prop)) (int_cont μ.cont)
    (fun x => mul_le_of_le_one_right (μ.nn _) (cosi_le n x))

def Law.ent (μ : Law) := ∫ x, μ.f x * log (μ.f x) ∂H

lemma Law.relative (μ : Law) (hμ : ∀ x, 0 < μ.f x) {w : T → ℝ} (hw : Continuous w)
    (hp : ∀ x, 0 < w x) :
    (∫ x, μ.f x * log (w x) ∂H) - log (∫ x, w x ∂H) ≤ μ.ent := by
  let Z := ∫ x, w x ∂H
  have hz : 0 < Z := int_positive hw hp
  have hc : Continuous (fun x => log (μ.f x)) := μ.cont.log (fun x => (hμ x).ne')
  have hc' : Continuous (fun x => log (w x)) := hw.log (fun x => (hp x).ne')
  have hh (x : T) :
      μ.f x * log (w x) - μ.f x * log Z - μ.f x * log (μ.f x) ≤ w x / Z - μ.f x := by
    have h := log_le_sub_one_of_pos (div_pos (div_pos (hp x) hz) (hμ x))
    rw [log_div (div_pos (hp x) hz).ne' (hμ x).ne', log_div (hp x).ne' hz.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h (μ.nn x)
    rw [mul_sub (μ.f x) (w x / Z / μ.f x), mul_div_cancel₀ _ (hμ x).ne', mul_one] at h'
    linarith
  have hi := integral_mono (μ := H)
    (int_cont (show Continuous (fun x =>
      μ.f x * log (w x) - μ.f x * log Z - μ.f x * log (μ.f x)) from
      ((μ.cont.mul hc').sub (μ.cont.mul continuous_const)).sub (μ.cont.mul hc)))
    (int_cont (show Continuous (fun x => w x / Z - μ.f x) by have fχ := cont_χ; have fc := cont_cosi; have fm := μ.cont; fun_prop)) hh
  have ic : Integrable (fun x => μ.f x * log (μ.f x)) H := int_cont (μ.cont.mul hc)
  have ic' : Integrable (fun x => μ.f x * log (w x)) H := int_cont (μ.cont.mul hc')
  have ic'' : Integrable (fun x => μ.f x * log (w x) - μ.f x * log Z) H :=
    ic'.sub ((int_cont μ.cont).mul_const _)
  rw [integral_sub ic'' ic,
    integral_sub ic' (int_cont (by have fχ := cont_χ; have fc := cont_cosi; have fm := μ.cont; fun_prop)),integral_mul_const,
    integral_sub (int_cont (by have fχ := cont_χ; have fc := cont_cosi; have fm := μ.cont; fun_prop)) (int_cont μ.cont),integral_div,
    μ.mass,one_mul,show (∫ x, w x ∂H) = Z from rfl,div_self hz.ne'] at hi
  exact sub_nonpos.mp (hi.trans (sub_self (1:ℝ)).le)

lemma Law.ent_nonneg (μ : Law) (hμ : ∀ x, 0 < μ.f x) : 0 ≤ μ.ent := by
  simpa using μ.relative hμ (w := fun _ => 1) continuous_const (fun _ => one_pos)

end Green411
end
end

-- Dichotomy.Word
section
noncomputable section
open Finset Real
namespace Green411

def Word (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (z : ℤ) : Prop :=
  ∃ c : ℕ → ℤ, (∑ i ∈ s, (c i).natAbs) ≤ N ∧ (∑ i ∈ s, c i * a i) = z

variable {a : ℕ → ℤ} {s : Finset ℕ} {N M : ℕ} {x y : ℤ}

lemma Word.zero (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) : Word a s N 0 :=
  ⟨0,by simp⟩

lemma Word.add (hx : Word a s N x) (hy : Word a s M y) : Word a s (N+M) (x+y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  refine ⟨fun i => c i+d i,?_,by simp only [add_mul,sum_add_distrib]⟩
  apply le_trans (sum_le_sum (s := s) fun i _ => Int.natAbs_add_le (c i) (d i))
  rw [sum_add_distrib]
  exact Nat.add_le_add hc hd

lemma Word.neg (hx : Word a s N x) : Word a s N (-x) := by
  obtain ⟨c,hc,rfl⟩ := hx
  exact ⟨fun i => -c i, by simpa using hc,by simp⟩

lemma Word.gen {i : ℕ} (hi : i ∈ s) (a : ℕ → ℤ) : Word a s 1 (a i) := by
  refine ⟨fun j => if j = i then 1 else 0,?_,?_⟩
  · simp [apply_ite Int.natAbs,hi]
  · simp [ite_mul,hi]

lemma Word.insert {i : ℕ} (hi : i ∉ s) (hx : Word a s N x) : Word a (insert i s) N x := by
  obtain ⟨c,hc,rfl⟩ := hx
  let d := Function.update c i 0
  have he (j : ℕ) (hj : j ∈ s) : d j = c j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨d,?_,?_⟩
  · rw [sum_insert hi,show d i = 0 from Function.update_self _ _ _,Int.natAbs_zero,zero_add]
    exact (sum_congr rfl fun j hj => congrArg Int.natAbs (he j hj)).le.trans hc
  · rw [sum_insert hi,show d i = 0 from Function.update_self _ _ _,zero_mul,zero_add]
    exact sum_congr rfl fun j hj => by rw [he j hj]

lemma Word.sum {α : Type*} (u : Finset α) {v : α → ℤ} (h : ∀ i ∈ u, Word a s N (v i)) :
    Word a s (u.card*N) (∑ i ∈ u, v i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Word.zero a s 0
  | @insert i t hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (t.card*N)]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma weight_nat {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (N : ℕ) :
    (∑ k ∈ range (N+1), exp (-u*k)) ≤ 2/u := by
  let f (k : ℕ) := exp (-u*k)
  have he (k : ℕ) : u * f (k+1) ≤ f k - f (k+1) := by
    have hh : exp u * f (k+1) = f k := by
      unfold f
      rw [← exp_add]
      push_cast
      congr 1
      ring
    linarith only [hh,mul_le_mul_of_nonneg_right (add_one_le_exp u)
      (by unfold f; positivity : 0 ≤ f (k+1))]
  have hh : u * (∑ k ∈ range N, f (k+1)) ≤ 1 := by
    rw [Finset.mul_sum]
    apply le_trans (sum_le_sum fun k _ => he k)
    rw [sum_range_sub']
    simpa [f] using (sub_le_self (f 0) (by unfold f; positivity : 0 ≤ f N))
  change (∑ k ∈ range (N+1), f k) ≤ _
  rw [sum_range_succ',le_div_iff₀ hu,show f 0 = 1 by simp [f]]
  linarith only [hu',hh]

lemma weight_box {b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    (∑ z ∈ box N, exp (-(exp (-b))*z.natAbs)) ≤ exp (b+2) := by
  let u := exp (-b)
  let f (z : ℤ) := exp (-u*z.natAbs)
  let L := (range (N+1)).image (fun i : ℕ => (i : ℤ))
  let R := (range (N+1)).image (fun i : ℕ => -(i : ℤ))
  have hs : box N ⊆ L ∪ R := by
    intro z hz
    rw [box,mem_Icc] at hz
    by_cases h : 0 ≤ z
    · exact mem_union_left _ (mem_image.mpr ⟨z.natAbs,mem_range.mpr (by omega),by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z.natAbs,mem_range.mpr (by omega),by omega⟩)
  have hu : 0 < u := exp_pos _
  have hu' : u ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hL : (∑ z ∈ L, f z) ≤ 2/u := by
    refine le_trans (sum_image_le_of_nonneg (fun _ _ => (exp_pos _).le)) ?_
    simpa [f] using weight_nat hu hu' N
  have hR : (∑ z ∈ R, f z) ≤ 2/u := by
    refine le_trans (sum_image_le_of_nonneg (fun _ _ => (exp_pos _).le)) ?_
    simpa [f] using weight_nat hu hu' N
  change (∑ z ∈ box N, f z) ≤ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (exp_pos _).le)) ?_
  have hi : 0 ≤ ∑ z ∈ L ∩ R, f z := sum_nonneg fun _ _ => (exp_pos _).le
  have he : 2/u + 2/u ≤ exp (b+2) := by
    unfold u
    rw [exp_neg,div_inv_eq_mul,exp_add]
    have h2 : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [add_one_le_exp 1]
    linarith only [mul_le_mul_of_nonneg_left h2 (exp_pos b).le]
  linarith only [sum_union_inter (f := f) (s₁ := L) (s₂ := R),hi,hL,hR,he]

theorem word_count {b : ℝ} (hb : 0 ≤ b) {A : Finset ℤ} (ha : ∀ z ∈ A, Word a s N z) :
    (A.card:ℝ) ≤ exp (s.card * (b+2) + exp (-b)*N) := by
  let u := exp (-b)
  let weight (z : ℤ) := exp (-u*z.natAbs)
  have hc (z : ℤ) : ∃ c : ℕ → ℤ, z ∈ A →
      (∑ i ∈ s, (c i).natAbs) ≤ N ∧ (∑ i ∈ s, c i * a i) = z := by
    by_cases hz : z ∈ A
    · obtain ⟨c,hc⟩ := ha z hz
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose c hc using hc
  let e (z : ℤ) (i : ↥s) := c z i.val
  let D : Finset (↥s → ℤ) := Fintype.piFinset (fun _ => box N)
  let w (v : ↥s → ℤ) := ∏ i, weight (v i)
  have hi : Set.InjOn e (A : Set ℤ) := by
    intro x hx y hy he
    rw [← (hc x hx).2,← (hc y hy).2]
    exact sum_congr rfl fun i h => by rw [show c x i = c y i from congrFun he ⟨i,h⟩]
  have hs : A.image e ⊆ D := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := (single_le_sum (f := fun j => (c z j).natAbs)
      (fun _ _ => Nat.zero_le _) i.property).trans (hc z hz).1
    change c z i.val ∈ box N
    rw [box,mem_Icc]
    omega
  have hw (z : ℤ) (hz : z ∈ A) : exp (-u*N) ≤ w (e z) := by
    change _ ≤ ∏ i ∈ s.attach, weight (c z i.val)
    rw [prod_attach s (fun i => weight (c z i))]
    unfold weight
    rw [← exp_sum,← Finset.mul_sum,← Nat.cast_sum,exp_le_exp]
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hc z hz).1) (neg_nonpos.mpr (exp_pos _).le)
  have hcnt := sum_le_sum_of_injOn (s := A) (t := D) (f := fun _ => exp (-u*N)) (g := w)
    e hi hs hw (fun _ _ _ => prod_nonneg (fun _ _ => (exp_pos _).le))
  rw [sum_const,nsmul_eq_mul] at hcnt
  have hub : (∑ v ∈ D, w v) ≤ exp (s.card*(b+2)) := by
    unfold D w
    rw [sum_prod_piFinset _ (fun _ : ↥s => weight),prod_const,card_univ,Fintype.card_coe,
      exp_nat_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (weight_box hb N) _
  apply le_of_mul_le_mul_right _ (exp_pos (-u*N))
  refine (hcnt.trans hub).trans_eq ?_
  rw [← exp_add]
  unfold u
  congr 1
  ring

end Green411
end
end

-- Dichotomy.Discrete
section
noncomputable section
open Finset Real
namespace Green411

structure Discrete where
  S : Finset ℤ
  p : ℤ → ℝ
  nn : ∀ i, 0 ≤ p i
  off : ∀ i, i ∉ S → p i = 0
  total : ∑ i ∈ S, p i = 1

namespace Discrete
variable (Q R : Discrete)
def av (f : ℤ → ℝ) := ∑ i ∈ Q.S, Q.p i * f i

@[simp] lemma av_const (c : ℝ) : Q.av (fun _ => c) = c := by rw [av,← sum_mul,Q.total,one_mul]

lemma av_add (f g : ℤ → ℝ) : Q.av (fun i => f i + g i) = Q.av f + Q.av g := by
  simp only [av,mul_add,sum_add_distrib]

lemma av_sub (f g : ℤ → ℝ) : Q.av (fun i => f i - g i) = Q.av f - Q.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

lemma av_lmul (c : ℝ) (f : ℤ → ℝ) : Q.av (fun i => c * f i) = c * Q.av f := by
  simp only [av,Finset.mul_sum,mul_left_comm c]

lemma av_rmul (f : ℤ → ℝ) (c : ℝ) : Q.av (fun i => f i * c) = Q.av f * c := by
  simp only [av,Finset.sum_mul,mul_assoc]

lemma av_mono {f g : ℤ → ℝ} (h : ∀ i, f i ≤ g i) : Q.av f ≤ Q.av g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (Q.nn i))

lemma av_le {f : ℤ → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : Q.av f ≤ c :=
  (Q.av_mono h).trans_eq (Q.av_const _)

lemma av_sq (f : ℤ → ℝ) : Q.av f ^ 2 ≤ Q.av (fun i => f i ^ 2) := by
  have hh := Q.av_mono (f := fun i => 2 * Q.av f * f i - Q.av f ^ 2) (g := fun i => f i^2)
    (fun i => by nlinarith only [sq_nonneg (f i-Q.av f)])
  rw [av_sub,av_lmul,av_const] at hh
  linarith

lemma commute (f : ℤ → ℤ → ℝ) :
    Q.av (fun i => R.av (fun j => f i j)) = R.av (fun j => Q.av (fun i => f i j)) := by
  simp only [av,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def origin : Discrete where
  S := {0}
  p i := if i = 0 then 1 else 0
  nn := fun _ => by split <;> simp
  off := by intro i hi; simp_all
  total := by simp

@[simp] lemma av_origin (f : ℤ → ℝ) : origin.av f = f 0 := by simp [av,origin]

def pool := Q.S ×ˢ R.S
def combine (x : ℤ × ℤ) := x.1+x.2
def convolution := (Q.pool R).image combine
def amt (n : ℤ) := ∑ z ∈ Q.pool R with combine z = n, Q.p z.1 * R.p z.2

lemma amt_sum (f : ℤ → ℝ) :
    (∑ n ∈ Q.convolution R, Q.amt R n * f n) =
    Q.av (fun i => R.av (fun j => f (i+j))) := by
  have hh : ∀ z ∈ Q.pool R, combine z ∈ Q.convolution R := fun z hz => mem_image_of_mem _ hz
  have he := sum_fiberwise_of_maps_to hh (fun z => Q.p z.1 * R.p z.2 * f (combine z))
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro n _
    rw [amt,Finset.sum_mul]
    exact sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2])
  · simp only [pool,combine,sum_product,av,Finset.mul_sum,mul_assoc]

def conv : Discrete where
  S := Q.convolution R
  p := Q.amt R
  nn n := sum_nonneg fun _ _ => mul_nonneg (Q.nn _) (R.nn _)
  off := by
    intro i hi
    apply sum_eq_zero
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact (hi (mem_image.mpr ⟨_,hz,he⟩)).elim
  total := by simpa using Q.amt_sum R (fun _ => 1)

lemma av_conv (f : ℤ → ℝ) :
    (Q.conv R).av f = Q.av (fun i => R.av (fun j => f (i+j))) := Q.amt_sum R f

def walk : ℕ → Discrete
  | 0 => origin
  | k+1 => Q.conv (walk k)

lemma av_walk (k : ℕ) (f : ℤ → ℝ) :
    (Q.walk (k+1)).av f = Q.av (fun i => (Q.walk k).av (fun j => f (i+j))) := by
  rw [walk,av_conv]

lemma word_walk {a : ℕ → ℤ} {s : Finset ℕ} {N : ℕ} (h : ∀ i ∈ Q.S, Word a s N i)
    (k : ℕ) : ∀ i ∈ (Q.walk k).S, Word a s (k*N) i := by
  induction k with
  | zero =>
    intro i hi
    have hi' : i = 0 := by simpa [walk,origin] using hi
    rw [hi']
    exact Word.zero _ _ _
  | succ k ih =>
    intro i hi
    rw [walk] at hi
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rw [add_mul,one_mul,add_comm]
    exact (h x hx).add (ih y hy)

lemma shifted_sum (t : ℤ) : (∑ i ∈ Q.S, Q.p (i+t)) ≤ 1 := by
  have hinj : Set.InjOn (· + t) (Q.S:Set ℤ) := by intro i _ j _ e; exact add_right_cancel e
  rw [← sum_image hinj (f := Q.p)]
  let A := Q.S.image (· + t)
  have he : (∑ i ∈ Q.S, Q.p i) = ∑ i ∈ A ∪ Q.S, Q.p i :=
    sum_subset subset_union_right (fun i _ hi => Q.off _ hi)
  exact (sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => Q.nn i)).trans_eq
    (he.symm.trans Q.total)

end Discrete
end Green411
end
end

-- Dichotomy.Variation
section
noncomputable section
open Finset Real
namespace Green411.Discrete

variable (Q : Discrete)
def vary (f : ℤ → ℝ) := Q.av (fun i => f i ^ 2) - Q.av f ^ 2
def cov (w f : ℤ → ℝ) := Q.av (fun i => w i * f i) - Q.av w * Q.av f
def after (h : ℕ) (f : ℤ → ℝ) (i : ℤ) := (Q.walk h).av (fun j => f (i+j))
def perturb (h : ℕ) (w f : ℤ → ℝ) := Q.cov w (Q.after h f)

lemma cov_sq {w : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (f : ℤ → ℝ) :
    Q.cov w f ^ 2 ≤ Q.vary f := by
  have he : Q.cov w f = Q.av (fun i => w i * (f i - Q.av f)) := by
    simp only [cov,mul_sub,av_sub,av_rmul]
  have hh (i : ℤ) : (w i * (f i - Q.av f))^2 ≤
      f i ^ 2 - 2*Q.av f * f i + Q.av f ^ 2 := by
    rw [mul_pow,show f i ^ 2 - 2*Q.av f * f i + Q.av f ^ 2 = (f i - Q.av f)^2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw i).1 (hw i).2)
  rw [he]
  refine (Q.av_sq _).trans ((Q.av_mono hh).trans_eq ?_)
  rw [av_add,av_sub,av_lmul,av_const,vary]
  ring

lemma perturb_succ (h : ℕ) (w f : ℤ → ℝ) :
    Q.perturb (h+1) w f = Q.av (fun i => Q.perturb h w (fun z => f (i+z))) := by
  unfold perturb cov after
  simp only [av_walk,av_sub,av_lmul]
  have hc := Q.commute Q (fun i k => w i * (Q.walk h).av (fun j => f (i+(k+j))))
  simp only [av_lmul] at hc
  rw [hc]
  have he (i k j : ℤ) : i+(k+j) = k+(i+j) := by omega
  congr 1
  apply congrArg Q.av
  funext k
  apply congrArg Q.av
  funext i
  simp only [he i k]

lemma variance_walk (h : ℕ) (f : ℤ → ℝ) :
    (Q.walk (h+1)).vary f = Q.vary (Q.after h f) +
      Q.av (fun i => (Q.walk h).vary (fun z => f (i+z))) := by
  unfold vary after
  simp only [av_walk,av_sub]
  ring

theorem perturb_sq (h : ℕ) {w : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (f : ℤ → ℝ) :
    ((h:ℝ)+1) * Q.perturb h w f ^ 2 ≤ (Q.walk (h+1)).vary f := by
  induction h generalizing f with
  | zero =>
    rw [Q.variance_walk]
    have hc : 0 ≤ Q.av (fun i => (Q.walk 0).vary (fun z => f (i+z))) := by
      exact sum_nonneg fun i _ => mul_nonneg (Q.nn _) (sub_nonneg.mpr ((Q.walk 0).av_sq _))
    rw [Nat.cast_zero,zero_add,one_mul]
    exact (Q.cov_sq hw _).trans (le_add_of_nonneg_right hc)
  | succ h ih =>
    rw [Q.variance_walk]
    have h1 : Q.perturb (h+1) w f ^ 2 ≤ Q.vary (Q.after (h+1) f) := Q.cov_sq hw _
    have h2 : ((h:ℝ)+1) * Q.perturb (h+1) w f ^ 2 ≤
        Q.av (fun i => (Q.walk (h+1)).vary (fun z => f (i+z))) := by
      rw [Q.perturb_succ]
      refine le_trans (mul_le_mul_of_nonneg_left (Q.av_sq _) (by positivity)) ?_
      rw [← av_lmul]
      exact Q.av_mono (fun i => ih (fun z => f (i+z)))
    rw [Nat.cast_succ]
    linarith only [h1,h2]

lemma perturb_bound (h : ℕ) {w : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |Q.perturb h w f| ≤ 1 / √((h:ℝ)+1) := by
  have h1 : (Q.walk (h+1)).vary f ≤ 1 := by
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((Q.walk (h+1)).av_le fun i => pow_le_one₀ (hf i).1 (hf i).2)
  have he := (Q.perturb_sq h hw f).trans h1
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  rw [sq_abs,div_pow,sq_sqrt (by positivity),one_pow,le_div_iff₀ (by positivity),mul_comm]
  exact he

end Green411.Discrete
end
end

-- Dichotomy.Overlap
section
noncomputable section
open Finset Real
namespace Green411

lemma shift_sum (S : Finset ℤ) (t : ℤ) {f g : ℤ → ℝ} (hf : ∀ i, i ∉ S → f i = 0)
    (hg : ∀ i, i ∉ S → g i = 0) (he : ∀ i, f i = g (i+t)) :
    ∑ i ∈ S, f i = ∑ i ∈ S, g i := by
  have hi : Set.InjOn (· + t) (S : Set ℤ) := by intro i _ j _ e; exact add_right_cancel e
  rw [sum_congr (s₂ := S) (g := fun i => g (i+t)) rfl (fun i _ => he i),← sum_image hi]
  apply sum_congr_of_eq_on_inter
  · exact fun i _ h => hg i h
  · intro i _ h
    have hh : i-t ∉ S := fun h' => h (mem_image.mpr ⟨i-t,h',sub_add_cancel _ _⟩)
    simpa [he] using hf (i-t) hh
  · exact fun _ _ _ => rfl

namespace Discrete
variable (Q : Discrete)
def affinity (t : ℤ) := ∑ i ∈ Q.S, √(Q.p i) * √(Q.p (i+t))
def overlap (t : ℤ) := ∑ i ∈ Q.S, min (Q.p i) (Q.p (i+t))
def tilt (t i : ℤ) := min (Q.p i) (Q.p (i+t)) / Q.p i

lemma overlap_nn (t : ℤ) : 0 ≤ Q.overlap t :=
  sum_nonneg fun _ _ => le_min (Q.nn _) (Q.nn _)

lemma affinity_sq (t : ℤ) : Q.affinity t ^ 2 ≤ 2 * Q.overlap t := by
  let f (i : ℤ) := min (Q.p i) (Q.p (i+t))
  let g (i : ℤ) := max (Q.p i) (Q.p (i+t))
  have hf (i : ℤ) : 0 ≤ f i := le_min (Q.nn _) (Q.nn _)
  have hg (i : ℤ) : 0 ≤ g i := (Q.nn _).trans (le_max_left _ _)
  have hu : ∑ i ∈ Q.S, g i ≤ 2 := by
    have hh : ∑ i ∈ Q.S, g i ≤ ∑ i ∈ Q.S, (Q.p i + Q.p (i+t)) := by
      exact sum_le_sum (fun i _ => max_le (le_add_of_nonneg_right (Q.nn _))
        (le_add_of_nonneg_left (Q.nn _)))
    rw [sum_add_distrib,Q.total] at hh
    linarith only [hh,Q.shifted_sum t]
  have he : Q.affinity t = ∑ i ∈ Q.S, √(f i)*√(g i) := by
    apply sum_congr rfl
    intro i _
    rw [← sqrt_mul (Q.nn i),← sqrt_mul (hf i)]
    unfold f g
    rw [min_mul_max]
  rw [he]
  refine le_trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
    (sum_sqrt_mul_sqrt_le Q.S hf hg) 2) ?_
  rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => hf _),sq_sqrt (sum_nonneg fun _ _ => hg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right hu (Q.overlap_nn _)

lemma tilt_bounds (t i : ℤ) : 0 ≤ Q.tilt t i ∧ Q.tilt t i ≤ 1 := by
  have hp := Q.nn i
  have hq := Q.nn (i+t)
  unfold tilt
  rcases hp.eq_or_lt with h|h
  · simp [←h]
  · exact ⟨div_nonneg (le_min hp hq) hp,(div_le_one h).mpr (min_le_left _ _)⟩

lemma tilt_weight (t i : ℤ) : Q.p i * Q.tilt t i = min (Q.p i) (Q.p (i+t)) := by
  unfold tilt
  rcases (Q.nn i).eq_or_lt with h|h
  · rw [← h,zero_mul,min_eq_left (Q.nn _)]
  · exact mul_div_cancel₀ _ h.ne'

lemma tilt_mean (t : ℤ) : Q.av (Q.tilt t) = Q.overlap t := by
  simp only [av,tilt_weight,overlap]

lemma tilt_switch (t : ℤ) (f : ℤ → ℝ) :
    Q.av (fun i => Q.tilt t i * f (i+t)) = Q.av (fun i => Q.tilt (-t) i * f i) := by
  unfold av
  apply shift_sum _ t
  · intro i hi; rw [Q.off _ hi,zero_mul]
  · intro i hi; rw [Q.off _ hi,zero_mul]
  · intro i
    rw [← mul_assoc,← mul_assoc,tilt_weight,tilt_weight,add_neg_cancel_right,min_comm]

lemma tilt_symm (t : ℤ) : Q.av (Q.tilt t) = Q.av (Q.tilt (-t)) := by
  simpa only [mul_one] using Q.tilt_switch t (fun _ => 1)

lemma perturb_shift (h : ℕ) (t : ℤ) (f : ℤ → ℝ) :
    Q.perturb h (Q.tilt (-t)) f - Q.perturb h (Q.tilt t) (fun z => f (z+t)) =
      Q.overlap t * ((Q.walk (h+1)).av (fun z => f (z+t)) - (Q.walk (h+1)).av f) := by
  have he (i : ℤ) : Q.after h (fun z => f (z+t)) i = Q.after h f (i+t) := by
    unfold after
    simp only [add_right_comm i _ t]
  unfold perturb cov
  rw [← tilt_symm,tilt_mean,← tilt_switch]
  have hs : Q.av (fun i => Q.tilt t i * Q.after h (fun z => f (z+t)) i) =
      Q.av (fun i => Q.tilt t i * Q.after h f (i+t)) := by simp_rw [he]
  rw [hs,av_walk,av_walk]
  unfold after
  ring

def Near (t : ℤ) : Prop :=
  ∀ f : ℤ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → |Q.av (fun z => f (z+t)) - Q.av f| ≤ 1/4

theorem walk_near (h : ℕ) (t : ℤ)
    (hs : 16 ≤ Q.affinity t ^ 2 * √((h:ℝ)+1)) : (Q.walk (h+1)).Near t := by
  intro f hf
  have he := mul_le_mul_of_nonneg_right (Q.affinity_sq t)
    (sqrt_nonneg ((h:ℝ)+1))
  have hp : 0 < √((h:ℝ)+1) := by positivity
  have hbig : 8 ≤ Q.overlap t * √((h:ℝ)+1) := by linarith
  have ho : 0 < Q.overlap t := by
    by_contra! h
    linarith only [hbig,mul_nonpos_of_nonpos_of_nonneg h hp.le]
  apply le_of_mul_le_mul_left _ ho
  rw [← abs_of_pos ho,← abs_mul,← perturb_shift,abs_of_pos ho]
  refine le_trans (abs_sub _ _) ?_
  refine le_trans (add_le_add (Q.perturb_bound h (Q.tilt_bounds _) hf)
    (Q.perturb_bound h (Q.tilt_bounds _) (fun i => hf (i+t)))) ?_
  rw [← add_div,div_le_iff₀ hp]
  linarith only [hbig]

lemma overlap_affinity (t : ℤ) : Q.overlap t ≤ Q.affinity t := by
  apply sum_le_sum
  intro i _
  rw [← sqrt_mul (Q.nn _)]
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (Q.nn _) (Q.nn _)) (Q.nn _)

lemma affinity_diff {x y : ℤ} (hx : Q.Near x) (hy : Q.Near y) : 1/2 ≤ Q.affinity (x-y) := by
  let t := x-y
  let f (z : ℤ) : ℝ := if Q.p z < Q.p (z-t) then 1 else 0
  have hf (z : ℤ) : 0 ≤ f z ∧ f z ≤ 1 := by unfold f; split <;> norm_num
  have he (z : ℤ) :
      min (Q.p z) (Q.p (z+t)) = Q.p z - Q.p z * f (z+t) + Q.p (z+t) * f (z+t) := by
    unfold f
    rw [add_sub_cancel_right]
    split
    · rename_i h; rw [min_eq_right h.le]; ring
    · rename_i h; rw [min_eq_left (le_of_not_gt h)]; ring
  have hs : (∑ z ∈ Q.S, Q.p (z+t) * f (z+t)) = ∑ z ∈ Q.S, Q.p z * f z := by
    apply shift_sum _ t
    · intro z hz
      have hh := Q.nn (z+t)
      simp [f,Q.off z hz,not_lt.mpr hh]
    · intro z hz; simp [Q.off z hz]
    · exact fun _ => rfl
  have hh : Q.overlap t = 1 - Q.av (fun z => f (z+t)) + Q.av f := by
    simp only [overlap,he,sum_add_distrib,sum_sub_distrib,Q.total,hs,av]
  have hx' := (abs_le.mp (hx (fun z => f (z-y)) (fun _ => hf _))).2
  have hy' := (abs_le.mp (hy (fun z => f (z-y)) (fun _ => hf _))).1
  simp only [add_sub_cancel_right] at hy'
  simp only [add_sub_assoc] at hx'
  refine le_trans ?_ (Q.overlap_affinity t)
  rw [hh]
  unfold t
  linarith only [hx',hy']

end Discrete
end Green411
end
end

-- Dichotomy.Training
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def mass (w : T → ℝ) := ∫ x, w x ∂H
def lin (p : ℝ) (n : ℤ) (x : T) := 1 + p * cosi n x
def riesz (a : ℕ → ℤ) (s : Finset ℕ) (p : ℝ) (x : T) := ∏ i ∈ s, lin p (a i) x
def gain (μ : Law) (w : T → ℝ) := (∫ x, μ.f x * log (w x) ∂H) - log (mass w)

lemma cont_lin (p : ℝ) (n : ℤ) : Continuous (lin p n) := by unfold lin; have fc := cont_cosi; fun_prop
lemma cont_riesz (a : ℕ → ℤ) (s : Finset ℕ) (p : ℝ) : Continuous (riesz a s p) :=
  continuous_finsetProd s (fun _i _ => cont_lin _ _)

lemma lin_bound {p : ℝ} (hp : 0 ≤ p) (n : ℤ) (x : T) :
    1-p ≤ lin p n x ∧ lin p n x ≤ 1+p := by
  unfold lin
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (neg_le_cosi n x) hp]
  · linarith only [mul_le_mul_of_nonneg_left (cosi_le n x) hp]

lemma lin_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (n : ℤ) (x : T) : 0 < lin p n x :=
  lt_of_lt_of_le (sub_pos.mpr hp') (lin_bound hp n x).1
lemma riesz_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (a : ℕ → ℤ) (s : Finset ℕ) (x : T) :
    0 < riesz a s p x := prod_pos (fun _ _ => lin_pos hp hp' _ _)
lemma mass_riesz_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (a : ℕ → ℤ) (s : Finset ℕ) :
    0 < mass (riesz a s p) :=
  int_positive (cont_riesz _ _ _) (riesz_pos hp hp' _ _)

lemma riesz_insert (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (p : ℝ) (x : T) :
    riesz a (insert i s) p x = lin p (a i) x * riesz a s p x := prod_insert hi

lemma mass_mul_lin {w : T → ℝ} (hw : Continuous w) (p : ℝ) (n : ℤ) :
    mass (fun x => lin p n x * w x) = mass w + p * moment w n := by
  have he (x : T) : lin p n x * w x = w x + p * (w x * cosi n x) := by unfold lin; ring
  unfold mass moment
  simp_rw [he]
  rw [integral_add (int_cont hw) (int_cont (by have fc := cont_cosi; fun_prop)),integral_const_mul]

lemma log_lin {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (n : ℤ) (x : T) :
    p * cosi n x - 2*p^2 ≤ log (lin p n x) := by
  let y := p * cosi n x
  have hy : |y| ≤ p := by
    unfold y
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (cosi_bound _ _)
  have hlo : 1/2 ≤ 1+y := by linarith only [(abs_le.mp hy).1,hp']
  have hh : 0 < 1+y := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at h
  have hs : y^2 ≤ p^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  change y - 2*p^2 ≤ log (1+y)
  have hc : y - 2*p^2 ≤ 1 - (1+y)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ hh]
    linarith only [hs,mul_le_mul_of_nonneg_left hlo (sq_nonneg p)]
  linarith only [hc,h]

lemma int_log_lin (μ : Law) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (n : ℤ) :
    p * moment μ.f n - 2*p^2 ≤ ∫ x, μ.f x * log (lin p n x) ∂H := by
  have hc := (cont_lin p n).log (fun x => (lin_pos hp (by linarith) n x).ne')
  have he (x : T) : p * (μ.f x * cosi n x) - μ.f x * (2*p^2) ≤ μ.f x * log (lin p n x) := by
    linarith only [mul_le_mul_of_nonneg_left (log_lin hp hp' n x) (μ.nn x)]
  have hh := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => p * (μ.f x * cosi n x) - μ.f x * (2*p^2)) by have fc := cont_cosi; have fm := Law.cont; have fl := cont_lin; fun_prop))
    (int_cont (μ.cont.fun_mul hc)) he
  rw [integral_sub (int_cont (by have fc := cont_cosi; have fm := Law.cont; have fl := cont_lin; fun_prop)) (int_cont (by have fc := cont_cosi; have fm := Law.cont; have fl := cont_lin; fun_prop)),
    integral_const_mul,integral_mul_const,μ.mass,one_mul] at hh
  exact hh

theorem gain_step (μ : Law) {δ : ℝ} (hp : 0 < δ) (hp' : δ ≤ 1) {n : ℤ}
    (hn : δ ≤ moment μ.f n) {w : T → ℝ} (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    (hbad : moment w n < δ/2 * mass w) :
    gain μ w + δ^2/32 ≤ gain μ (fun x => lin (δ/8) n x * w x) := by
  let p := δ/8
  have hu : 0 ≤ p := by unfold p; positivity
  have hv : p ≤ 1/2 := by unfold p; linarith
  have hpos := lin_pos hu (by linarith) n
  have hw0 : 0 < mass w := int_positive hw hw'
  have hb : log (mass (fun x => lin p n x * w x)) ≤ log (mass w) + p * (δ/2) := by
    have hm : 0 < mass (fun x => lin p n x * w x) :=
      int_positive (by have fc := cont_cosi; have fm := Law.cont; have fl := cont_lin; fun_prop) fun x => mul_pos (hpos x) (hw' x)
    apply le_trans (log_le_log hm (y := mass w * (1+p*(δ/2))) ?_)
    · rw [log_mul hw0.ne' (by positivity)]
      linarith only [log_le_sub_one_of_pos (show 0 < 1+p*(δ/2) by positivity)]
    · rw [mass_mul_lin hw]
      linarith only [mul_le_mul_of_nonneg_left hbad.le hu]
  have hc := (cont_lin p n).log (fun x => (hpos x).ne')
  have hd := hw.log (fun x => (hw' x).ne')
  have he (x : T) : μ.f x * log (lin p n x * w x) =
      μ.f x * log (lin p n x) + μ.f x * log (w x) := by
    rw [log_mul (hpos x).ne' (hw' x).ne',mul_add]
  change gain μ w + _ ≤ gain μ (fun x => lin p n x * w x)
  unfold gain
  simp_rw [he]
  rw [integral_add (int_cont (μ.cont.fun_mul hc)) (int_cont (μ.cont.fun_mul hd))]
  have hh := int_log_lin μ hu hv n
  have hn' := mul_le_mul_of_nonneg_left hn hu
  unfold p at *
  linarith only [hb,hh,hn']

end Green411
end
end

-- Dichotomy.List
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

structure Trained (F : Finset ℤ) (δ : ℝ) (s : Finset ℕ) (a : ℕ → ℤ) : Prop where
  done : ∀ n ∈ F, δ/2 * mass (riesz a s (δ/8)) ≤ moment (riesz a s (δ/8)) n

lemma Trained.nonempty {F : Finset ℤ} {s : Finset ℕ} {a : ℕ → ℤ} {δ : ℝ}
    (h : Trained F δ s a) (hf : F.Nonempty) (hz : 0 ∉ F) (hp : 0 < δ) :
    s.Nonempty := by
  obtain ⟨n,hn⟩ := hf
  have hn' : n ≠ 0 := by intro e; exact hz (e ▸ hn)
  by_contra! hfail
  have hh := h.done n hn
  simp [hfail,riesz,mass,moment,int_cosi hn'] at hh
  linarith

lemma append_riesz (a : ℕ → ℤ) (k : ℕ) (n : ℤ) (p : ℝ) :
    riesz (Function.update a k n) (range (k+1)) p =
      fun x => lin p n x * riesz a (range k) p x := by
  funext x
  rw [range_add_one,riesz_insert _ (notMem_range_self),Function.update_self]
  congr 1
  unfold riesz
  refine prod_congr rfl ?_
  intro i hi
  rw [Function.update_of_ne (mem_range.mp hi).ne]

theorem train {F : Finset ℤ} {δ : ℝ} (μ : Law) (hμ : ∀ x, 0 < μ.f x)
    (hp : 0 < δ) (hp' : δ ≤ 1) (hb : ∀ n ∈ F, δ ≤ moment μ.f n) :
    ∃ (s : Finset ℕ) (a : ℕ → ℤ), Trained F δ s a ∧ (s.card:ℝ) * δ^2 ≤ 32 * μ.ent := by
  have hw (s : Finset ℕ) (a : ℕ → ℤ) : ∀ x, 0 < riesz a s (δ/8) x :=
    riesz_pos (by positivity) (by linarith) a s
  have hbnd (s : Finset ℕ) (a : ℕ → ℤ) : gain μ (riesz a s (δ/8)) ≤ μ.ent :=
    μ.relative hμ (cont_riesz _ _ _) (hw s a)
  by_contra! hfail
  have grow (k : ℕ) : ∃ a : ℕ → ℤ, k * (δ^2/32) ≤ gain μ (riesz a (range k) (δ/8)) := by
    induction k with
    | zero =>
      exact ⟨0, by simp [riesz,gain,mass]⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih
      have hh := ha.trans (hbnd _ _)
      have hbad : ∃ n ∈ F, moment (riesz a (range k) (δ/8)) n <
          δ/2 * mass (riesz a (range k) (δ/8)) := by
        by_contra! h
        have h' := hfail (range k) a ⟨h⟩
        rw [card_range] at h'
        linarith
      obtain ⟨n,hn,hn'⟩ := hbad
      have hg := gain_step μ hp hp' (hb n hn) (cont_riesz _ _ _) (hw _ _) hn'
      use Function.update a k n
      rw [append_riesz,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left ha _).trans hg
  obtain ⟨k,hk⟩ := exists_nat_gt (μ.ent / (δ^2/32))
  obtain ⟨a,ha⟩ := grow k
  exact ((div_lt_iff₀ (by positivity)).mp hk).not_ge (ha.trans (hbnd _ _))

end Green411
end
end

-- Dichotomy.Cube
section
noncomputable section

open Finset
namespace Green411.Cube

abbrev Test := Finset ℕ → ℝ

def wt (s : Finset ℕ) (p : ℝ) (t : Finset ℕ) : ℝ :=
  ∏ i ∈ s, if i ∈ t then p else 1 - p

def av (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  ∑ t ∈ s.powerset, wt s p t * f t

def inc (i : ℕ) (f : Test) : Test := fun t => f (insert i t)

def diff (i : ℕ) (f : Test) : Test := fun t => f (insert i t) - f (t.erase i)

def variance (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  av s p (fun t => (f t)^2) - (av s p f)^2

def level (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  (p * (1 - p)) * ∑ i ∈ s, (av s p (diff i f))^2

def energy (s : Finset ℕ) (p : ℝ) (f : Test) : ℝ :=
  (p * (1 - p)) * ∑ i ∈ s, av s p (fun t => (diff i f t)^2)

variable {s : Finset ℕ} {a i : ℕ} {p : ℝ}

@[simp] lemma av_empty (p : ℝ) (f : Test) : av ∅ p f = f ∅ := by
  simp [av, wt]

lemma av_congr {f g : Test} (h : ∀ t ⊆ s, f t = g t) : av s p f = av s p g := by
  apply sum_congr rfl
  intro t ht
  rw [h t (mem_powerset.mp ht)]

lemma av_sub (s : Finset ℕ) (p : ℝ) (f g : Test) :
    av s p (fun t => f t - g t) = av s p f - av s p g := by
  simp [av, mul_sub, sum_sub_distrib]

lemma av_add (s : Finset ℕ) (p : ℝ) (f g : Test) :
    av s p (fun t => f t + g t) = av s p f + av s p g := by
  simp [av, mul_add, sum_add_distrib]

lemma av_mul (s : Finset ℕ) (p c : ℝ) (f : Test) :
    av s p (fun t => c * f t) = c * av s p f := by
  simp only [av, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma wt_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (s t : Finset ℕ) : 0 ≤ wt s p t := by
  exact prod_nonneg fun _ _ => by split <;> linarith

lemma av_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Test}
    (h : ∀ t ⊆ s, f t ≤ g t) : av s p f ≤ av s p g := by
  exact sum_le_sum fun t ht =>
    mul_le_mul_of_nonneg_left (h t (mem_powerset.mp ht)) (wt_nonneg hp hp' _ _)

lemma av_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    av (insert a s) p f = (1-p) * av s p f + p * av s p (inc a f) := by
  have hn : ∀ t ∈ s.powerset, a ∉ t := fun t ht h => ha (mem_powerset.mp ht h)
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact hn _ ht (mem_insert_self _ _)
  have hi : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
    intro u hu v hv e
    simpa [erase_insert (hn _ hu), erase_insert (hn _ hv)] using
      congrArg (fun t : Finset ℕ => t.erase a) e
  unfold av
  rw [powerset_insert, sum_union hd, sum_image hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    simp [wt, prod_insert ha, hn t ht, mul_assoc]
  · apply sum_congr rfl
    intro t ht
    have hh : wt s p (insert a t) = wt s p t := by
      apply prod_congr rfl
      intro i hi
      have hia : i ≠ a := by rintro rfl; contradiction
      simp [hia]
    rw [show wt (insert a s) p (insert a t) = p * wt s p (insert a t) by
      simp [wt, prod_insert ha], hh]
    simp [inc, mul_assoc]

@[simp] lemma av_const (s : Finset ℕ) (p c : ℝ) : av s p (fun _ => c) = c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [av_insert ha]
    rw [show inc a (fun _ => c) = (fun _ => c) from rfl, ih]
    ring

lemma inc_diff_comm (h : i ≠ a) (f : Test) : inc a (diff i f) = diff i (inc a f) := by
  funext t
  simp only [inc, diff, erase_insert_of_ne h.symm, insert_comm i a]

lemma diff_inc_self (a : ℕ) (f : Test) : inc a (diff a f) = diff a f := by
  funext t
  simp [inc, diff]

lemma av_diff_self (ha : a ∉ s) (p : ℝ) (f : Test) :
    av (insert a s) p (diff a f) = av s p (inc a f) - av s p f := by
  rw [av_insert ha, diff_inc_self, ← av_sub]
  have hh : av s p (diff a f) = av s p (fun t => inc a f t - f t) := by
    apply av_congr
    intro t ht
    simp [diff, inc, erase_eq_of_notMem (show a ∉ t from fun h => ha (ht h))]
  rw [hh]
  ring

lemma variance_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    variance (insert a s) p f = (1-p) * variance s p f + p * variance s p (inc a f) +
      (p*(1-p)) * (av s p (inc a f) - av s p f)^2 := by
  unfold variance
  rw [av_insert ha, av_insert ha,
    show inc a (fun t => (f t)^2) = (fun t => (inc a f t)^2) from rfl]
  ring

lemma diff_inc_sub (h : i ≠ a) (p : ℝ) (s : Finset ℕ) (f : Test) :
    av s p (diff i (diff a f)) =
      av s p (inc a (diff i f)) - av s p (fun t => diff i f (t.erase a)) := by
  rw [← av_sub]
  apply av_congr
  intro t _
  simp only [diff, inc, erase_insert_of_ne h, erase_insert_of_ne h.symm, insert_comm i a, erase_right_comm]
  ring

lemma av_diff_diff (ha : a ∉ s) (h : i ≠ a) (p : ℝ) (f : Test) :
    av s p (diff i (diff a f)) =
      av s p (diff i (inc a f)) - av s p (diff i f) := by
  rw [diff_inc_sub h, inc_diff_comm h]
  congr 1
  apply av_congr
  intro t ht
  rw [erase_eq_of_notMem (show a ∉ t from fun e => ha (ht e))]

lemma diff_out (ha : a ∉ s) (p : ℝ) (f : Test) :
    av s p (diff a f) = av s p (inc a f) - av s p f := by
  rw [← av_sub]
  apply av_congr
  intro t ht
  simp [diff, inc, erase_eq_of_notMem (show a ∉ t from fun e => ha (ht e))]

lemma level_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    level (insert a s) p f =
    (1-p) * level s p f + p * level s p (inc a f) +
      (p*(1-p)) * ((av s p (diff a f))^2 - level s p (diff a f)) := by
  have hh : (∑ i ∈ s, (av (insert a s) p (diff i f))^2) =
      (1-p) * (∑ i ∈ s, (av s p (diff i f))^2) +
      p * (∑ i ∈ s, (av s p (diff i (inc a f)))^2) -
      p*(1-p) * (∑ i ∈ s, (av s p (diff i (diff a f)))^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have h : i ≠ a := fun e => ha (e ▸ hi)
    rw [av_insert ha, inc_diff_comm h, av_diff_diff ha h]
    ring
  unfold level
  rw [sum_insert ha, hh, av_diff_self ha, diff_out ha]
  ring

lemma energy_insert (ha : a ∉ s) (p : ℝ) (f : Test) :
    energy (insert a s) p f =
    (1-p) * energy s p f + p * energy s p (inc a f) +
      (p*(1-p)) * av s p (fun t => (diff a f t)^2) := by
  have hh : (∑ i ∈ s, av (insert a s) p (fun t => (diff i f t)^2)) =
      (1-p) * (∑ i ∈ s, av s p (fun t => (diff i f t)^2)) +
      p * (∑ i ∈ s, av s p (fun t => (diff i (inc a f) t)^2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h : i ≠ a := fun e => ha (e ▸ hi)
    rw [av_insert ha]
    have h' : inc a (fun t => (diff i f t)^2) = fun t => (diff i (inc a f) t)^2 := by
      funext t
      exact congrArg (fun z : ℝ => z^2) (congrFun (inc_diff_comm h f) t)
    rw [h']
  have hh' : inc a (fun t => (diff a f t)^2) = fun t => (diff a f t)^2 := by
    funext t
    exact congrArg (fun z : ℝ => z^2) (congrFun (diff_inc_self a f) t)
  unfold energy
  rw [sum_insert ha, hh, av_insert ha, hh']
  ring

lemma level_nonneg (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Test) :
    0 ≤ level s p f := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (sum_nonneg fun _ _ => sq_nonneg _)

lemma level_le (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Test) :
    level s p f ≤ variance s p f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [level, variance]
  | @insert a s ha ih =>
    rw [level_insert ha, variance_insert ha, diff_out ha]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih f) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (inc a f)) hp))
      (mul_le_mul_of_nonneg_left (sub_le_self _ (level_nonneg s hp hp' _))
        (mul_nonneg hp (sub_nonneg.mpr hp')))

lemma second_order (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Test) :
    2 * variance s p f ≤ energy s p f + level s p f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [level, variance, energy]
  | @insert a s ha ih =>
    rw [level_insert ha, variance_insert ha, energy_insert ha, ← diff_out ha]
    have h := level_le s hp hp' (diff a f)
    unfold variance at h
    linarith only [mul_le_mul_of_nonneg_left (ih f) (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left (ih (inc a f)) hp,
      mul_le_mul_of_nonneg_left h (mul_nonneg hp (sub_nonneg.mpr hp'))]

lemma av_deriv (s : Finset ℕ) (p : ℝ) (f : Test) :
    HasDerivAt (fun q => av s q f) (∑ i ∈ s, av s p (diff i f)) p := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using (hasDerivAt_const p (f ∅))
  | @insert a s ha ih =>
    have hh : (∑ i ∈ s, av (insert a s) p (diff i f)) =
        (1-p) * (∑ i ∈ s, av s p (diff i f)) +
        p * (∑ i ∈ s, av s p (diff i (inc a f))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have h : i ≠ a := fun e => ha (e ▸ hi)
      rw [av_insert ha, inc_diff_comm h]
    rw [sum_insert ha, av_diff_self ha, hh]
    simp only [av_insert ha]
    convert (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).mul (ih f)).add
      ((hasDerivAt_id' p).mul (ih (inc a f))) using 1
    simp only [Pi.sub_apply]
    ring

end Green411.Cube
end
end

-- Dichotomy.Boost
section
noncomputable section
open Finset
namespace Green411.Cube

variable {s : Finset ℕ} {a i : ℕ} {p q : ℝ} {f : Test}

structure Event (f : Test) : Prop where
  mono : Monotone f
  bit : ∀ t, f t = 0 ∨ f t = 1

lemma Event.includeAt (h : Event f) (i : ℕ) : Event (inc i f) := by
  refine ⟨?_, fun _ => h.bit _⟩
  intro t t' htt'
  exact h.mono (insert_subset_insert _ htt')

lemma Event.diff_bit (h : Event f) (i : ℕ) (t : Finset ℕ) :
    diff i f t = 0 ∨ diff i f t = 1 := by
  have hh : f (t.erase i) ≤ f (insert i t) :=
    h.mono ((erase_subset i t).trans (subset_insert i t))
  unfold diff
  rcases h.bit (insert i t) with h1|h1 <;> rcases h.bit (t.erase i) with h2|h2 <;>
    simp only [h1,h2] at hh ⊢ <;> first | left; linarith | right; linarith

lemma Event.av_nonneg (h : Event f) (s : Finset ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ av s p f := by
  rw [← av_const s p 0]
  apply av_mono hp hp'
  intro t _
  rcases h.bit t with e|e <;> simp [e]

lemma Event.diff_nonneg (h : Event f) (s : Finset ℕ) (i : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ av s p (diff i f) := by
  rw [← av_const s p 0]
  apply av_mono hp hp'
  intro t _
  rcases h.diff_bit i t with e|e <;> simp [e]

lemma Event.av_mono_param (h : Event f) (s : Finset ℕ) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) : av s p f ≤ av s q f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rw [av_insert ha, av_insert ha]
    have hinc : av s q f ≤ av s q (inc a f) :=
      av_mono (hp.trans hpq) hq (fun t _ => h.mono (subset_insert a t))
    linarith only [mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr (hpq.trans hq)),
      mul_le_mul_of_nonneg_left (ih (h.includeAt a)) hp,
      mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hinc)]

lemma Event.deriv_lower (h : Event f) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hsmall : av s p f ≤ 1/10) (hi : ∀ i ∈ s, av s p (inc i f) ≤ 1/10) :
    3 * av s p f ≤ 2*p * ∑ i ∈ s, av s p (diff i f) := by
  have hh := second_order s hp hp' f
  have he : variance s p f = av s p f - (av s p f)^2 := by
    unfold variance
    congr 1
    apply av_congr
    intro t _
    rcases h.bit t with e|e <;> simp [e]
  have hdiff : ∀ i, (fun t => (diff i f t)^2) = diff i f := by
    intro i
    funext t
    rcases h.diff_bit i t with e|e <;> simp [e]
  have hsum : (∑ i ∈ s, (av s p (diff i f))^2) ≤
      (1/10) * ∑ i ∈ s, av s p (diff i f) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i him
    have hu : av s p (diff i f) ≤ 1/10 := by
      refine le_trans (av_mono hp hp' (g := inc i f) ?_) (hi i him)
      intro t _
      unfold diff inc
      exact sub_le_self _ (show (0 : ℝ) ≤ f (t.erase i) by rcases h.bit (t.erase i) with e|e <;> simp [e])
    rw [sq]
    exact mul_le_mul_of_nonneg_right hu (h.diff_nonneg _ _ hp hp')
  rw [he] at hh
  simp only [energy, level, hdiff] at hh
  have hnn := h.av_nonneg s hp hp'
  have ht := sum_nonneg (s := s) fun i _ => h.diff_nonneg s i hp hp'
  have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hp (sub_nonneg.mpr hp'))
  linarith only [hh, hm, mul_nonneg (sq_nonneg p) ht, mul_nonneg hp ht,
    mul_le_mul_of_nonneg_left hsmall hnn]

private lemma ratio_mono (h : Event f) (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hsmall : av s q f ≤ 1/10) (hi : ∀ i ∈ s, av s q (inc i f) ≤ 1/10) :
    (av s p f)^2 / p^3 ≤ (av s q f)^2 / q^3 := by
  let g (t : ℝ) := (av s t f)^2 / t^3
  let d (t : ℝ) := (∑ i ∈ s, av s t (diff i f))
  have hd (t : ℝ) (ht : t ∈ Set.Icc p q) :
      HasDerivAt g ((2 * av s t f * d t * t^3 - (av s t f)^2 * (3*t^2)) / (t^3)^2) t := by
    have ht0 := hp.trans_le ht.1
    simpa [g,d] using (((av_deriv s t f).fun_pow 2).fun_div
      ((hasDerivAt_id' t).fun_pow 3) (by change t^3 ≠ 0; positivity))
  have hmono : MonotoneOn g (Set.Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p q)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hx : t ∈ Set.Icc p q := interior_subset ht
    have ht0 := hp.trans_le hx.1
    have ht1 := hx.2.trans hq
    have hv : 3 * av s t f ≤ 2*t * d t :=
      h.deriv_lower ht0.le ht1 ((h.av_mono_param s ht0.le hx.2 hq).trans hsmall)
        (fun i him => ((h.includeAt i).av_mono_param s ht0.le hx.2 hq).trans (hi i him))
    rw [(hd t hx).deriv]
    apply div_nonneg _ (sq_nonneg _)
    linarith only [mul_nonneg (sub_nonneg.mpr hv)
      (mul_nonneg (h.av_nonneg s ht0.le ht1) (sq_nonneg t))]
  exact hmono ⟨le_rfl,hpq⟩ ⟨hpq,le_rfl⟩ hpq

theorem one_coordinate (h : Event f) (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hbig : p^3 < (av s p f)^2 * q^3) :
    1/10 < av s q f ∨ ∃ i ∈ s, 1/10 < av s q (inc i f) := by
  by_contra! hfail
  have hle := ratio_mono h hp hpq hq hfail.1 hfail.2
  have hq0 := hp.trans_le hpq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have hsq : (av s q f)^2 ≤ 1 := by
    nlinarith [h.av_nonneg s hq0.le hq, hfail.1]
  linarith only [hle, hbig, mul_le_mul_of_nonneg_right hsq (show 0 ≤ p^3 by positivity)]

end Green411.Cube
end
end

-- Dichotomy.Selection
section
noncomputable section
open Finset
namespace Green411.Cube

variable {s : Finset ℕ} {a i : ℕ} {p q : ℝ} {f g : Test}

lemma av_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ t ⊆ s, 0 ≤ f t) :
    0 ≤ av s p f := by
  exact sum_nonneg fun t ht => mul_nonneg (wt_nonneg hp hp' _ _) (hf t (mem_powerset.mp ht))

lemma av_le {b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ t ⊆ s, f t ≤ b) :
    av s p f ≤ b := (av_mono hp hp' (g := fun _ => b) hf).trans_eq (av_const _ _ _)

lemma le_av {b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ t ⊆ s, b ≤ f t) :
    b ≤ av s p f := (av_const s p b).symm.le.trans (av_mono hp hp' hf)

lemma av_sum {α : Type*} (s : Finset ℕ) (p : ℝ) (u : Finset α) (h : α → Test) :
    av s p (fun t => ∑ i ∈ u, h i t) = ∑ i ∈ u, av s p (h i) := by
  unfold av
  simp only [Finset.mul_sum]
  exact sum_comm

lemma av_card (s : Finset ℕ) (p : ℝ) : av s p (fun t => (t.card : ℝ)) = p*s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have he : av s p (inc a (fun t => (t.card : ℝ))) =
        av s p (fun t => (t.card : ℝ) + 1) := by
      apply av_congr
      intro t ht
      simp [inc, card_insert_of_notMem (show a ∉ t from fun e => ha (ht e))]
    rw [av_insert ha, he, av_add, av_const, ih, card_insert_of_notMem ha]
    push_cast
    ring

lemma av_mono_param (hf : Monotone f) (s : Finset ℕ)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    av s p f ≤ av s q f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rw [av_insert ha, av_insert ha]
    have hinc : av s q f ≤ av s q (inc a f) :=
      av_mono (hp.trans hpq) hq (fun t _ => hf (subset_insert a t))
    have hmf : Monotone (inc a f) := fun _ _ ht => hf (insert_subset_insert _ ht)
    linarith only [mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr (hpq.trans hq)),
      mul_le_mul_of_nonneg_left (ih hmf) hp, mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hinc)]

theorem tilted_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hf : Monotone f)
    (hg : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → p*(1-q) * g (insert i t) ≤ q*(1-p) * g t) :
    av s p (fun t => f t * g t) ≤ av s q f * av s p g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert a s ha ih =>
    have incl := subset_insert a s
    have hu := ih hf (g := g) fun i hi t ht => hg i (incl hi) t (ht.trans incl)
    have hv := ih (f := inc a f) (g := inc a g)
      (fun _ _ h => hf (insert_subset_insert _ h)) (by
        intro i hi t ht hit
        have hia : i ≠ a := fun e => ha (e ▸ hi)
        have hgi := hg i (incl hi) (insert a t) (insert_subset_insert _ ht) (by simp [hia,hit])
        simpa [inc, insert_comm i a] using hgi)
    have hw : p*(1-q) * av s p (inc a g) ≤ q*(1-p) * av s p g := by
      rw [← av_mul, ← av_mul]
      exact av_mono hp hp' (fun t ht => hg a (mem_insert_self _ _) t (ht.trans incl)
        (fun e => ha (ht e)))
    have hd : av s q f ≤ av s q (inc a f) :=
      av_mono hq hq' (fun t _ => hf (subset_insert a t))
    rw [av_insert ha, av_insert ha, av_insert ha]
    change (1-p)*av s p (fun t => f t * g t) +
      p*av s p (fun t => inc a f t * inc a g t) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left hv hp, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hw)]

theorem exists_good {α : Type*} [DecidableEq α] (u : Finset α) (hu : u.Nonempty)
    (s : Finset ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hpos : 0 < q * s.card)
    (P : α → Finset ℕ → Prop) [∀ i t, Decidable (P i t)]
    (h : ∀ i ∈ u, 1/10 ≤ av s q (fun t => if P i t then 1 else 0)) :
    ∃ t ⊆ s, (t.card : ℝ) ≤ 20 * (q * s.card) ∧
      (u.card : ℝ) / 20 ≤ ((u.filter fun i => P i t).card : ℝ) := by
  let d := q * (s.card : ℝ)
  let score (t : Finset ℕ) : ℝ := ((u.filter fun i => P i t).card : ℝ)
  have he : (u.card : ℝ) / 10 ≤ av s q score := by
    have hid : score = fun t => ∑ i ∈ u, if P i t then (1:ℝ) else 0 := by
      funext t
      simp [score]
    rw [hid, av_sum s q u (fun i t => if P i t then 1 else 0)]
    simpa [div_eq_mul_inv] using (sum_le_sum h)
  have hp : (0:ℝ) < u.card := by exact_mod_cast hu.card_pos
  by_contra! hfail
  let penalty : Test := fun t => (u.card : ℝ) / (20*d) * t.card
  have hd : 0 < d := hpos
  have hpval : av s q penalty = (u.card : ℝ) / 20 := by
    unfold penalty
    rw [av_mul, av_card]
    change _ * d = _
    field_simp
  have hlt : ∀ t ⊆ s, score t - penalty t < (u.card : ℝ)/20 := by
    intro t ht
    by_cases hsize : (t.card : ℝ) ≤ 20 * d
    · have hlt : score t < (u.card : ℝ)/20 := hfail t ht hsize
      exact lt_of_le_of_lt (sub_le_self _ (by unfold penalty; positivity)) hlt
    · have hh : score t ≤ (u.card : ℝ) := by
        unfold score
        exact_mod_cast card_filter_le u (fun i => P i t)
      have hpen : (u.card : ℝ) < penalty t := by
        unfold penalty
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (lt_of_not_ge hsize) hp
      linarith
  obtain ⟨t,ht,hm⟩ := s.powerset.exists_max_image (fun t => score t - penalty t)
    (by exact ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  have hh : av s q (fun v => score v - penalty v) ≤ score t - penalty t :=
    av_le hq hq' (fun v hv => hm v (mem_powerset.mpr hv))
  rw [av_sub, hpval] at hh
  linarith only [hh, he, hlt t (mem_powerset.mp ht)]

end Green411.Cube
end
end

-- Dichotomy.Mixture
section
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace Green411

def active (a : ℕ → ℤ) (s : Finset ℕ) := riesz a s (1/4)

lemma cont_active (a : ℕ → ℤ) (s : Finset ℕ) : Continuous (active a s) :=
  cont_riesz _ _ _
lemma active_pos (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : 0 < active a s x :=
  riesz_pos (by norm_num) (by norm_num) a s x
lemma active_mass (a : ℕ → ℤ) (s : Finset ℕ) : 0 < mass (active a s) :=
  mass_riesz_pos (by norm_num) (by norm_num) a s

lemma active_insert (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : T) :
    active a (insert i s) x = lin (1/4) (a i) x * active a s x := riesz_insert a hi _ _

lemma mix_value (a : ℕ → ℤ) (s : Finset ℕ) (δ : ℝ) (x : T) :
    Cube.av s (δ/2) (fun t => active a t x) = riesz a s (δ/8) x := by
  induction s using Finset.induction_on with
  | empty => simp [active,riesz]
  | @insert i s hi ih =>
    have he : Cube.av s (δ/2) (Cube.inc i (fun t => active a t x)) =
        lin (1/4) (a i) x * Cube.av s (δ/2) (fun t => active a t x) := by
      rw [← Cube.av_mul]
      exact Cube.av_congr (fun t ht => active_insert a (show i ∉ t from fun e => hi (ht e)) x)
    rw [Cube.av_insert hi,he,ih,riesz_insert a hi]
    unfold lin
    ring

lemma mix_mass (a : ℕ → ℤ) (s : Finset ℕ) (δ : ℝ) :
    Cube.av s (δ/2) (fun t => mass (active a t)) = mass (riesz a s (δ/8)) := by
  unfold mass
  simp_rw [← mix_value,Cube.av]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop))]
  simp only [integral_const_mul]

lemma mix_moment (a : ℕ → ℤ) (s : Finset ℕ) (δ : ℝ) (n : ℤ) :
    Cube.av s (δ/2) (fun t => moment (active a t) n) = moment (riesz a s (δ/8)) n := by
  unfold moment
  simp_rw [← mix_value,Cube.av,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop))]
  simp only [integral_const_mul]

lemma active_ratio (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    3/4 * mass (active a s) ≤ mass (active a (insert i s)) ∧
    mass (active a (insert i s)) ≤ 5/4 * mass (active a s) := by
  unfold mass
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono (int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop)) (int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop))
    intro x
    rw [active_insert a hi]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(lin_bound (by norm_num : (0:ℝ) ≤ 1/4) (a i) x).1]) (active_pos _ _ _).le
  · apply integral_mono (int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop)) (int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop))
    intro x
    rw [active_insert a hi]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(lin_bound (by norm_num : (0:ℝ) ≤ 1/4) (a i) x).2]) (active_pos _ _ _).le

def hit (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) (s : Finset ℕ) : Prop :=
  ∃ t ⊆ s, δ/4 * mass (active a t) ≤ moment (active a t) n
def flag (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) (s : Finset ℕ) : ℝ := if hit a δ n s then 1 else 0

lemma hit_mono (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) : Monotone (hit a δ n) := by
  intro s t h hs
  obtain ⟨r,hr,h⟩ := hs
  exact ⟨r,hr.trans ‹s ≤ t›,h⟩

lemma flag_event (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) : Cube.Event (flag a δ n) := by
  constructor
  · intro s t h
    by_cases hs : hit a δ n s
    · simp [flag,hs,hit_mono a δ n h hs]
    · simp [flag,hs]; split <;> norm_num
  · intro s
    unfold flag
    split <;> simp

lemma flag_bound (a : ℕ → ℤ) {δ : ℝ} (hd : 0 ≤ δ) (n : ℤ) (t : Finset ℕ) :
    moment (active a t) n - δ/4 * mass (active a t) ≤ flag a δ n t * mass (active a t) := by
  have hm := active_mass a t
  unfold flag
  split
  · rw [one_mul]
    apply le_trans (sub_le_self _ (by positivity))
    exact integral_mono (int_cont (by have fa := cont_active; have fc := cont_cosi; fun_prop)) (int_cont (cont_active a t))
      (fun x => mul_le_of_le_one_right (active_pos a t x).le (cosi_le n x))
  · rename_i h
    exact (sub_nonpos.mpr (le_of_not_ge (fun hh => h ⟨t,Subset.rfl,hh⟩))).trans_eq (zero_mul _).symm

theorem Trained.hit_prob {F : Finset ℤ} {s : Finset ℕ} {a : ℕ → ℤ} {δ : ℝ}
    (h : Trained F δ s a) (hp : 0 < δ) (hp' : δ ≤ 1) {n : ℤ} (hn : n ∈ F) :
    δ/4 ≤ Cube.av s δ (flag a δ n) := by
  let g (t : Finset ℕ) := mass (active a t)
  have he (i : ℕ) (_ : i ∈ s) (t : Finset ℕ) (_ : t ⊆ s) (hi : i ∉ t) :
      δ/2 * (1-δ) * g (insert i t) ≤ δ * (1-δ/2) * g t := by
    have hu : 0 ≤ δ/2 * (1-δ) := mul_nonneg (by positivity) (sub_nonneg.mpr hp')
    refine le_trans (mul_le_mul_of_nonneg_left (active_ratio a hi).2 hu) ?_
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (active_mass _ _).le
  have he' := Cube.tilted_le (by positivity : 0 ≤ δ/2) (by linarith) hp.le hp'
    (flag_event a δ n).mono he
  have h1 := (Cube.av_mono (s := s) (by positivity : 0 ≤ δ/2) (by linarith)
    (f := fun t => moment (active a t) n - δ/4 * mass (active a t))
    (g := fun t => flag a δ n t * mass (active a t))
    (fun t _ => flag_bound a hp.le n t)).trans he'
  unfold g at h1
  rw [Cube.av_sub,Cube.av_mul,mix_mass,mix_moment] at h1
  apply le_of_mul_le_mul_right _ (mass_riesz_pos (by positivity : 0 ≤ δ/8) (by linarith) a s)
  linarith only [h1,h.done n hn]

end Green411
end
end

-- Dichotomy.Blocks
section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

def RealTest (u : ℤ → ℝ) (M : ℝ) := TestBound Set.univ (fun n => (u n : ℂ)) M

def block (v : ℤ → ℝ) (N : ℕ) (x : T) : ℂ :=
  ((box N).card : ℂ)⁻¹ * trig (box N ×ˢ box (2*N)) (fun z => z.1-z.2)
    (fun z => (v (z.1-z.2) : ℂ)) x

lemma cont_block (v : ℤ → ℝ) (N : ℕ) : Continuous (block v N) :=
  continuous_const.mul (cont_trig _ _ _)

lemma coeff_block (v : ℤ → ℝ) (N : ℕ) (n : ℤ) :
    fourierCoeff (block v N) n =
      ((box N).card : ℂ)⁻¹ * (∑ i ∈ box N, if i-n ∈ box (2*N) then (v n : ℂ) else 0) := by
  unfold block
  rw [fourierCoeff.const_mul, coeff_trig, sum_product]
  congr 1
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j ∈ box (2*N), if j = i-n then (v n : ℂ) else 0 := by
      apply sum_congr rfl
      intro j _
      change (if i-j = n then (v (i-j) : ℂ) else 0) = _
      by_cases h : i-j = n
      · simp [show j = i-n by omega]
      · simp [h, show j ≠ i-n by omega]
    _ = _ := by simp

lemma coeff_inside (v : ℤ → ℝ) (N : ℕ) {n : ℤ} (hn : n ∈ box N) :
    fourierCoeff (block v N) n = (v n : ℂ) := by
  rw [coeff_block]
  have hi (i : ℤ) (h : i ∈ box N) : i-n ∈ box (2*N) := by
    simp only [box,mem_Icc] at *
    omega
  rw [sum_congr (s₂ := box N) (g := fun _ => (v n : ℂ)) rfl (fun i h => ite_eq_left (hi i h)),
    sum_const, nsmul_eq_mul, inv_mul_cancel_left₀]
  rw [box_card]
  exact_mod_cast (by omega : 2*N+1 ≠ 0)

lemma coeff_outside (v : ℤ → ℝ) (N : ℕ) {n : ℤ} (hn : n ∉ box (3*N)) :
    fourierCoeff (block v N) n = 0 := by
  rw [coeff_block, sum_eq_zero, mul_zero]
  intro i hi
  apply ite_eq_right
  simp only [box,mem_Icc] at *
  omega

lemma coeff_block_real (v : ℤ → ℝ) (N : ℕ) (n : ℤ) :
    (fourierCoeff (block v N) n).im = 0 := by
  rw [coeff_block]
  simp [Complex.mul_im, Complex.inv_im, apply_ite Complex.im]

lemma block_norm {v : ℤ → ℝ} {M : ℝ} (hv : RealTest v M) (hM : 0 ≤ M) (N : ℕ) :
    (∫ x, ‖block v N x‖ ∂H) ≤ 2*M := by
  have he := TestBound.integral hv (box N ×ˢ box (2*N)) (fun z => z.1-z.2) (fun _ => 1)
  simp only [one_mul] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (raw_pair_bound N) hM)
  simp only [block,norm_mul,norm_inv,Complex.norm_natCast,integral_const_mul]
  have hcard : (0:ℝ) < (box N).card := by rw [box_card]; positivity
  apply (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hcard.le)).trans
  exact le_of_eq (by field_simp)

lemma RealTest.bound {v : ℤ → ℝ} {M : ℝ} (hv : RealTest v M) (n : ℤ) : |v n| ≤ M := by
  simpa using TestBound.pointwise hv (Set.mem_univ n)

lemma interpolate_block {v : ℤ → ℝ} {M : ℝ} (hv : RealTest v M) (hM : 0 ≤ M)
    (s W : Finset ℤ) (hd : Disjoint s W) :
    ∃ (g : T → ℂ) (U : Finset ℤ), Continuous g ∧
      (∫ x, ‖g x‖ ∂H) ≤ (2+W.card)*M ∧ s ⊆ U ∧ Disjoint U W ∧
      (∀ n ∈ s, fourierCoeff g n = (v n : ℂ)) ∧
      (∀ n ∉ U, fourierCoeff g n = 0) ∧
      (∀ n, (fourierCoeff g n).im = 0) := by
  obtain ⟨N,hN⟩ := subset_box (s ∪ W)
  let c (n : ℤ) := (v n : ℂ)
  let g := block v N - poly W c
  have hc : Continuous g := (cont_block v N).sub (cont_poly W c)
  have he (n : ℤ) : fourierCoeff g n =
      fourierCoeff (block v N) n - (if n ∈ W then (v n : ℂ) else 0) := by
    have hh := fourierCoeff.add (int_cont (cont_block v N))
      (int_cont (cont_poly W c).neg)
    have hneg : fourierCoeff (-(poly W c)) n = -fourierCoeff (poly W c) n := by
      rw [int_fourier, int_fourier, ← integral_neg]
      simp
    rw [show g = block v N + -(poly W c) by simp [g,sub_eq_add_neg],
      hh, Pi.add_apply, hneg, coeff_poly]
    rfl
  refine ⟨g, box (3*N) \ W, hc, ?_, ?_, Finset.sdiff_disjoint, ?_, ?_, ?_⟩
  · have hb : (∫ x, ‖poly W c x‖ ∂H) ≤ W.card * M := by
      have hh (x : T) : ‖poly W c x‖ ≤ W.card * M := by
        apply (poly_bound W c x).trans
        simpa [c] using sum_le_sum (s := W) (fun i _ => hv.bound i)
      simpa using integral_mono (μ := H) (int_cont (cont_poly W c).norm) (integrable_const _) hh
    have hi := integral_mono (μ := H) (int_cont hc.norm)
      ((int_cont (cont_block v N).norm).add (int_cont (cont_poly W c).norm))
      (show (fun x => ‖g x‖) ≤ _ from fun x => norm_sub_le _ _)
    simp only [Pi.add_apply] at hi
    rw [integral_add (int_cont (cont_block v N).norm) (int_cont (cont_poly W c).norm)] at hi
    linarith only [block_norm hv hM N, hb, hi]
  · intro n hn
    have h := hN (mem_union_left W hn)
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,disjoint_left.mp hd hn⟩
    simp only [box,mem_Icc] at *
    omega
  · intro n hn
    rw [he, ite_eq_right (disjoint_left.mp hd hn), sub_zero, coeff_inside v N (hN (mem_union_left W hn))]
  · intro n hn
    rw [he]
    by_cases hw : n ∈ W
    · rw [ite_eq_left hw, coeff_inside v N (hN (mem_union_right s hw)), sub_self]
    · rw [ite_eq_right hw, sub_zero, coeff_outside v N (fun h => hn (Finset.mem_sdiff.mpr ⟨h,hw⟩))]
  · intro n
    rw [he, Complex.sub_im, coeff_block_real]
    split <;> simp

end Green411
end
end

