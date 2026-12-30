import Conjectures.Bsd.PortErStripZeroFree.L008
import Conjectures.Bsd.PortErStripZeroFree.L012
import Conjectures.Bsd.PortErStripZeroFree.L019

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Hecke/LFunctions/Poisson.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Real Matrix

def ec (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

@[simp] theorem norm_additiveCharacter₂ (x) : ‖ec x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem additiveCharacter_add₂ (x y) : ec (x + y) = ec x * ec y := by simp only [ec, ← Complex.exp_add]; push_cast; ring_nf
@[simp] theorem additiveCharacter_zero₂ : ec 0 = 1 := by simp [ec]
theorem continuous_additiveCharacter₄ : Continuous ec := by unfold ec; fun_prop

theorem additiveCharacter_eq_one {x : ℝ} : ec x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ec, Complex.exp_eq_one_iff, show ((2 * π * x : ℝ) : ℂ) * Complex.I = x * (2 * π * Complex.I) by push_cast; ring]
  exact exists_congr fun n => (mul_left_inj' Complex.two_pi_I_ne_zero).trans (by norm_cast)

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℂ}

def pt (n : ι → ℤ) : ι → ℝ := fun i => n i

theorem summable_lattice : Summable fun n : ι → ℤ => exp (-(Fintype.card ι : ℝ) * ‖pt n‖) := by
  classical
  have g : Summable fun n : ℤ => exp (-|(n : ℝ)|) :=
    .of_nat_of_neg (by simpa using summable_exp_neg_nat) (by simpa using summable_exp_neg_nat)
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' n : ℤ, exp (-|(n : ℝ)|)) (fun _ => (exp_pos _).le) fun s => ?_
  calc _ ≤ ∑ n ∈ s, ∏ i, exp (-|(n i : ℝ)|) := Finset.sum_le_sum fun n _ => by
        rw [← exp_sum, exp_le_exp]
        simpa [pt] using Pi.sum_norm_apply_le_norm (pt n)
    _ ≤ ∑ n ∈ Fintype.piFinset fun i => s.image (β := ℤ) (· i), ∏ i, exp (-|(n i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n h => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ h)
          fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← Finset.prod_univ_sum _ fun _ (n : ℤ) => exp (-|(n : ℝ)|)]; gcongr
        exact g.sum_le_tsum _ fun _ _ => (exp_pos _).le

theorem Fast.summable (h : Fast f) : Summable fun n => f (pt n) := by
  obtain ⟨C, k⟩ := h.bound (Fintype.card ι)
  exact (summable_lattice.mul_left C).of_norm_bounded fun _ => k _

theorem Fast.translate {E : Type*} [NormedAddCommGroup E] {f : E → ℂ} (h : Fast f) (a : E) : Fast fun x => f (a + x) :=
  h.comp (by fun_prop) (a := 1) (b := ‖a‖) fun x => by simpa using norm_sub_le (a + x) a

theorem Fast.continuous_tsum (h : Fast f) : Continuous fun x => ∑' n, f (x + pt n) := by
  obtain ⟨C, hC, k⟩ := h.bound' (Fintype.card ι)
  have := h.1
  refine continuous_iff_continuousAt.2 fun x => ContinuousOn.continuousAt ?_ (Metric.closedBall_mem_nhds x one_pos)
  refine continuousOn_tsum (fun n => by fun_prop) (summable_lattice.mul_left (C * exp (Fintype.card ι * (‖x‖ + 1))))
    fun n y hy => (k _).trans ?_
  rw [mul_assoc C, ← exp_add]; gcongr C * exp ?_
  have : ‖pt n‖ ≤ ‖y + pt n‖ + ‖y‖ := by simpa using norm_sub_le (y + pt n) y
  nlinarith [norm_le_of_mem_closedBall hy, (Fintype.card ι).cast_nonneg (α := ℝ)]

def hat (f : (ι → ℝ) → ℂ) (y : ι → ℝ) : ℂ := ∫ x, ec (-(y ⬝ᵥ x)) * f x

theorem tiles_cube : Tiles pt {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} := by
  refine ⟨by measurability, fun x => ?_⟩
  choose n a b using fun i => existsUnique_sub_zsmul_mem_Ioc one_pos (x i) 0
  exact ⟨n, by simpa [pt] using a, fun m h => funext fun i => b i _ (by simpa [pt] using h i)⟩

open UnitAddTorus in
theorem Fast.poisson (h : Fast f) (s : Summable fun m => hat f (pt m)) (x : ι → ℝ) :
    HasSum (fun m => hat f (pt m) * ec (pt m ⬝ᵥ x)) (∑' n, f (x + pt n)) := by
  let q (x : ι → ℝ) : UnitAddTorus ι := fun i => x i
  have hq : IsOpenQuotientMap q := .piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have key (x) : ∑' n, f (Function.surjInv hq.1 (q x) + pt n) = ∑' n, f (x + pt n) := by
    have this (i) : ∃ k : ℤ, Function.surjInv hq.1 (q x) i = x i + k := by
      obtain ⟨k, e⟩ := QuotientAddGroup.eq.1 (congrFun (Function.surjInv_eq hq.1 (q x)) i).symm
      exact ⟨k, by simp at e; linarith⟩
    choose k e using this
    rw [← (Equiv.addLeft k).tsum_eq fun n => f (x + pt n)]
    exact tsum_congr fun n => congrArg f (funext fun i => by simp [e, pt, add_assoc])
  let F : C(UnitAddTorus ι, ℂ) := ⟨fun y => ∑' n, f (Function.surjInv hq.1 y + pt n),
    hq.continuous_comp_iff.1 (h.continuous_tsum.congr fun x => (key x).symm)⟩
  have wave (m x) : mFourier m (q x) = ec (pt m ⬝ᵥ x) := by
    simp only [mFourier, ContinuousMap.coe_mk, q, fourier_coe_apply, ec, dotProduct, pt, ← Complex.exp_sum]
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]; congr 2; ext; ring
  have coeff : mFourierCoeff F = fun m => hat f (pt m) := funext fun m => by
    rw [mFourierCoeff_eq_integral _ _ fun _ => 0, hat,
      ← tiles_cube.integral_tsum (h.mul (by (have fRule := @continuous_additiveCharacter₄; fun_prop)) (B := 1) (D := 0) (by simp)).integrable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change mFourier (-m) (q x) * ∑' n, _ = _
    rw [key, wave, ← tsum_mul_left]
    refine tsum_congr fun n => congrArg (· * _) ?_
    rw [dotProduct_add, neg_add, additiveCharacter_add₂, (additiveCharacter_eq_one (x := -(pt m ⬝ᵥ pt n))).2 ⟨-(m ⬝ᵥ n), by simp [dotProduct, pt]⟩]
    simp [dotProduct, pt]
  have := hasSum_mFourier_series_apply_of_summable (f := F) (coeff ▸ s) (q x)
  rw [coeff] at this
  simpa only [wave, smul_eq_mul, F, ContinuousMap.coe_mk, key] using this

theorem Fast.poisson_matrix [DecidableEq ι] (h : Fast f) (k : Fast (hat f)) {M N : Matrix ι ι ℝ} (e : Nᵀ * M = 1) (x) :
    ∃ S, HasSum (fun n => f (M *ᵥ (x + pt n))) S ∧
      HasSum (fun m => hat f (N *ᵥ pt m) * ec (pt m ⬝ᵥ x)) (|M.det| * S) := by
  have uM : IsUnit M.det := isUnit_det_of_left_inverse e
  have uN : IsUnit N.det := det_transpose N ▸ isUnit_det_of_right_inverse e
  have g : Fast fun x => f (M *ᵥ x) :=
    h.comp_linear (e := M.mulVecLin) (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 uM))
  have g' : Fast fun x => hat f (N *ᵥ x) :=
    k.comp_linear (e := N.mulVecLin) (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 uN))
  have tr (y) : hat (fun x => |M.det| * f (M *ᵥ x)) y = hat f (N *ᵥ y) := by
    have dot (x) : (N *ᵥ y) ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ x := by
      rw [← vecMul_transpose N, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec]
    have c := h.1
    have := integral_map (μ := volume) (toLin' M).continuous_of_finiteDimensional.aemeasurable
      (f := fun x => ec (-((N *ᵥ y) ⬝ᵥ x)) * f x) (Continuous.aestronglyMeasurable (by (have fRule := @continuous_additiveCharacter₄; fun_prop)))
    rw [map_matrix_volume_pi_eq_smul_volume_pi uM.ne_zero, integral_smul_measure] at this
    simp only [toLin'_apply, dot] at this
    simp only [hat, mul_left_comm (ec _), integral_const_mul, ← this]
    simp [uM.ne_zero]
  refine ⟨_, (g.translate x).summable.hasSum, ?_⟩
  simpa only [tr, tsum_mul_left] using (g.const_mul (|M.det| : ℝ)).poisson (by simpa only [tr] using g'.summable) x

def lin (c : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c

theorem lin_apply (c : ι → ℂ) (x) : lin c x = ∑ i, c i * x i := by
  simp [lin, Fintype.linearCombination_apply, mul_comm]

variable {κ : Type*} (c : κ → ι → ℂ)

def gauss (s : Finset κ) (x : ι → ℝ) : ℂ := (∏ k ∈ s, lin (c k) x) * (exp (-π * ∑ i, x i ^ 2) : ℝ)

theorem gauss_cons {s k} (h : k ∉ s) : gauss c (s.cons k h) = fun x => lin (c k) x * gauss c s x := by
  ext; simp only [gauss, Finset.prod_cons, mul_assoc]

theorem fast_gauss (s) : Fast (gauss c s) := by
  induction s using Finset.cons_induction with
  | cons k s h ih => rw [gauss_cons]; exact ih.lin_mul _
  | empty =>
    refine ⟨by unfold gauss; simp only [Finset.prod_empty]; fun_prop, fun A => ⟨exp (A ^ 2), fun x => ?_⟩⟩
    have : ‖x‖ ≤ √(∑ i, x i ^ 2) := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i =>
      abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i))
    rw [le_sqrt (norm_nonneg _) (by positivity)] at this
    rw [gauss, Finset.prod_empty, one_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
    nlinarith [two_le_pi, sq_nonneg (A - ‖x‖), sq_nonneg A, sq_nonneg ‖x‖]

theorem integral_gauss {s : Finset κ} (o : (s : Set κ).Pairwise fun k l => c k ⬝ᵥ c l = 0) (w : ι → ℂ) :
    ∫ x, Complex.exp (lin w x) * gauss c s x = (∏ k ∈ s, c k ⬝ᵥ w / (2 * π)) * Complex.exp (w ⬝ᵥ w / (4 * π)) := by
  induction s using Finset.cons_induction generalizing w with
  | empty =>
    simpa [gauss, lin_apply, Complex.exp_add, dotProduct, sq, mul_comm] using
      GaussianFourier.integral_cexp_neg_mul_sum_add (b := π) (by simpa using pi_pos) w
  | cons k s h ih =>
    have d := ((fast_gauss c s).exp_mul (lin w)).hasDerivAt (μ := volume) (lin (c k)) .univ 0
    have e (u : ℂ) : ∫ x, Complex.exp (u * lin (c k) x) * (Complex.exp (lin w x) * gauss c s x) =
        (∏ l ∈ s, c l ⬝ᵥ w / (2 * π)) * Complex.exp ((w ⬝ᵥ w + u * (2 * (c k ⬝ᵥ w) + u * (c k ⬝ᵥ c k))) / (4 * π)) := by
      convert ih (o.mono (by simp)) (w + u • c k) using 2
      · ext x
        rw [← mul_assoc, ← Complex.exp_add]
        simp [lin_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_comm]
      · refine Finset.prod_congr rfl fun l m => ?_
        have : c l ⬝ᵥ c k = 0 := o (by simp [m]) (by simp) (by grind)
        simp [this]
      · simp [dotProduct_comm w (c k)]; ring_nf
    simp only [Measure.restrict_univ, e] at d
    have := d.unique ((((((hasDerivAt_id' 0).fun_mul ((hasDerivAt_mul_const (c k ⬝ᵥ c k)).const_add _)).const_add _).div_const
      _).cexp).const_mul _)
    simp only [zero_mul, Complex.exp_zero, one_mul, add_zero] at this
    simp only [gauss_cons, mul_left_comm (Complex.exp _), this, Finset.prod_cons]
    ring

theorem hat_gauss {s : Finset κ} (o : (s : Set κ).Pairwise fun k l => c k ⬝ᵥ c l = 0) :
    hat (gauss c s) = fun y => (-Complex.I) ^ s.card * gauss c s y := by
  ext y
  convert integral_gauss c o (fun i => -Complex.I * (2 * π) * y i) using 1
  · simp only [hat, ec, lin_apply, dotProduct]; congr; ext x; congr 2
    push_cast; rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]; congr; ext; ring
  · rw [gauss, ← mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have : (π : ℂ) ≠ 0 := by simp
    push_cast
    simp only [lin_apply, dotProduct, Finset.sum_div, Finset.mul_sum]
    congr 2
    · ext k; congr; ext i; field_simp
    · congr; ext i; field_simp; simp only [Complex.I_sq]; ring

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/LFunctions/IdealLatticePoisson.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Real Matrix Module ComplexConjugate
open ComplexEmbedding (conjugate)
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

def tr (y : K) : ℂ := ec (Algebra.trace ℚ K y)

theorem tr_add (y z : K) : tr (y + z) = tr y * tr z := by simp [tr, additiveCharacter_add₂]

theorem tr_eq_one {y : K} : tr y = 1 ↔ ∃ n : ℤ, Algebra.trace ℚ K y = n :=
  additiveCharacter_eq_one.trans (exists_congr fun n => by norm_cast)

variable (K) in
abbrev diff : Ideal (𝓞 K) := differentIdeal ℤ (𝓞 K)

theorem mem_dual {𝔞 𝔟 : Ideal (𝓞 K)} {δ : 𝓞 K} (h : δ ≠ 0) (e : 𝔞 * 𝔟 * diff K = .span {δ}) (y : K) :
    (∀ a ∈ 𝔞, tr (y * a) = 1) ↔ ∃ b ∈ 𝔟, (b : K) / δ = y := by
  have ha : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 fun k => by
    simp [k, eq_comm (a := ⊥), h] at e
  have hd := FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero (α := FractionalIdeal (𝓞 K)⁰ K))
  have : (𝔟 : FractionalIdeal (𝓞 K)⁰ K) = .spanSingleton _ (δ : K) * FractionalIdeal.dual ℤ ℚ 𝔞 := by
    rw [← FractionalIdeal.coeIdeal_span_singleton, ← e, FractionalIdeal.dual_eq_mul_inv, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_mul, coeIdeal_differentIdeal ℤ ℚ]
    field_simp
  have hδ : (δ : K) ≠ 0 := by simpa using h
  have := congrArg ((δ : K) * y ∈ ·) this
  simp only [FractionalIdeal.mem_singleton_mul, mul_right_inj' hδ, exists_eq_right', FractionalIdeal.mem_dual ha,
    FractionalIdeal.mem_coeIdeal, eq_iff_iff] at this
  simp only [div_eq_iff hδ, mul_comm y δ, tr_eq_one]
  refine .trans ?_ this.symm
  simp [eq_comm (a := Algebra.trace ℚ K _)]

def coords (r : (K →+* ℂ) → ℝ) (s : ℝ) : K →ₗ[ℚ] (K →+* ℂ) → ℝ :=
  (AddMonoidHom.mk' (fun a σ => r σ * ((σ a).re + s * (σ a).im)) fun a b => by ext; simp; ring).toRatLinearMap

theorem coords_apply (r s) (a : K) (σ) : coords r s a σ = r σ * ((σ a).re + s * (σ a).im) := rfl

theorem sum_conjugate {f g : (K →+* ℂ) → ℝ} (h : ∀ σ, f σ + f (conjugate σ) = 2 * g σ) : ∑ σ, f σ = ∑ σ, g σ := by
  have := Finset.sum_congr (s₁ := .univ) rfl fun σ _ => h σ
  rw [Finset.sum_add_distrib, (ComplexEmbedding.involutive_conjugate K).bijective.sum_comp, ← Finset.mul_sum] at this
  linarith

theorem coords_dot {r r' : (K →+* ℂ) → ℝ} (h : ∀ σ, r σ * r' σ = 1) (a b : K) :
    coords r (-1) a ⬝ᵥ coords r' 1 b = Algebra.trace ℚ K (a * b) := by
  have := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := a * b))
  rw [eq_ratCast, Complex.ratCast_re, Complex.re_sum, ← (RingHom.equivRatAlgHom K ℂ).sum_comp] at this
  refine .trans (sum_conjugate fun σ => ?_) this.symm
  simp only [coords_apply, mul_mul_mul_comm (r _), h]
  simp; ring

theorem sum_places {M : Type*} [AddCommMonoid M] (f : InfinitePlace K → M) :
    ∑ σ : K →+* ℂ, f (.mk σ) = ∑ v, v.mult • f v := by
  rw [← Finset.sum_fiberwise' _ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]

theorem prod_places {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ σ : K →+* ℂ, f (.mk σ) = ∏ v, f v ^ v.mult := by
  rw [← Finset.prod_fiberwise' _ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]

variable (K) in
structure Harmonic where
  σ : InfinitePlace K → K →+* ℂ
  k : InfinitePlace K → ℕ
  mk_eq (v) : InfinitePlace.mk (σ v) = v
  le {v} : v.IsReal → k v ≤ 1

def radius (x : InfinitePlace K → ℝ) (v : InfinitePlace K) : ℝ := exp (x v / v.mult)

namespace Harmonic
variable (P : Harmonic K)

def bell (x : InfinitePlace K → ℝ) (a : K) : ℂ :=
  ∏ v, (radius x v * P.σ v a) ^ P.k v * (exp (-π * (v.mult * (radius x v * v a) ^ 2)) : ℝ)

def form (σ : K →+* ℂ) : (K →+* ℂ) → ℂ :=
  Pi.single σ ((1 + Complex.I) / 2) + Pi.single (conjugate σ) ((1 - Complex.I) / 2)

def factors : Finset ((_ : InfinitePlace K) × ℕ) := Finset.univ.sigma fun v => .range (P.k v)

theorem orthogonal : (P.factors : Set ((_ : InfinitePlace K) × ℕ)).Pairwise fun i j =>
    form (P.σ i.1) ⬝ᵥ form (P.σ j.1) = 0 := by
  rintro ⟨v, i⟩ hi ⟨w, j⟩ hj ne
  have ne' : conjugate (P.σ w) ≠ P.σ v := fun e => by
    obtain rfl : w = v := by simpa [P.mk_eq] using congrArg InfinitePlace.mk e
    have := P.le (v := w) ⟨_, ComplexEmbedding.isReal_iff.2 e, P.mk_eq w⟩
    simp [factors] at hi hj ne; omega
  have inv := ComplexEmbedding.involutive_conjugate K
  have ne'' : P.σ w ≠ conjugate (P.σ v) := fun e => ne' (e ▸ inv _)
  simp only [form, dotProduct_add, dotProduct_single, Pi.add_apply, Pi.single_apply, ne', ne'', inv.injective.eq_iff]
  split_ifs <;> first | contradiction | simp [Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 2400000 in
theorem gauss_coords (x) {s : ℝ} (hs : s ^ 2 = 1) (a : K) :
    gauss (fun i => form (P.σ i.1)) P.factors (coords (fun σ => radius x (.mk σ)) s a) =
      ∏ v, (radius x v * ((P.σ v a).re + s * (P.σ v a).im * Complex.I)) ^ P.k v *
        (exp (-π * (v.mult * (radius x v * v a) ^ 2)) : ℝ) := by
  rw [gauss, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← exp_sum, ← Finset.mul_sum, factors, Finset.prod_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp only [Finset.prod_const, Finset.card_range, lin_apply]
    congr 1
    change form _ ⬝ᵥ _ = _
    simp [form, coords_apply, P.mk_eq]; ring
  · congr 3
    simp only [← nsmul_eq_mul, ← sum_places]
    refine sum_conjugate fun σ => ?_
    simp [coords_apply, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    linear_combination 2 * radius x (.mk σ) ^ 2 * (σ a).im ^ 2 * hs

theorem poisson : ∃ c : ℂ, ∀ {𝔞 𝔟 : Ideal (𝓞 K)} {δ : 𝓞 K}, δ ≠ 0 → 𝔞 * 𝔟 * diff K = .span {δ} → ∀ x (a₀ : K),
    ∃ S, HasSum (fun a : 𝔞 => P.bell x (a₀ + a.1)) S ∧
      HasSum (fun b : 𝔟 => c * conj (P.bell (-x) (b.1 / δ)) * tr (b.1 / δ * a₀))
        (𝔞.absNorm * (exp (∑ v, x v) : ℝ) * S) := by
  let b₀ : Basis (K →+* ℂ) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  let J : Matrix (K →+* ℂ) (K →+* ℂ) ℝ := .of fun σ i => coords 1 1 (b₀ i : K) σ
  refine ⟨(-Complex.I) ^ P.factors.card / |J.det|, fun {𝔞 𝔟 δ} hδ e x a₀ => ?_⟩
  have ha : 𝔞 ≠ ⊥ := fun k => by simp [k, eq_comm (a := ⊥), hδ] at e
  have bI := 𝔞.selfBasis b₀ ha
  let j : 𝔞 →+ K := .mk' (fun a => a.1) (by simp)
  obtain ⟨b, hb⟩ : ∃ b : Basis (K →+* ℂ) ℚ K, ∀ i, b i = j (bI i) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank ((LinearIndependent.iff_fractionRing ℤ ℚ).1
      (bI.linearIndependent.map_injOn j.toIntLinearMap (RingOfIntegers.coe_injective.comp Subtype.val_injective).injOn))
      (Embeddings.card K ℂ), by simp⟩
  let mat (r s) (b : Basis (K →+* ℂ) ℚ K) : Matrix (K →+* ℂ) (K →+* ℂ) ℝ := .of fun σ i => coords r s (b i) σ
  have vec (r s b) (q : _ → ℚ) : mat r s b *ᵥ (fun i => q i) = coords r s (b.equivFun.symm q) := by
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul]
    ext σ; simp [mat, mulVec, dotProduct, Rat.smul_def, mul_comm]
  have inv (σ) : radius (-x) (.mk σ) * radius x (.mk σ) = 1 := by simp [radius, ← exp_add, neg_div]
  have det : |(mat (fun σ => radius x (.mk σ)) 1 b).det| = exp (∑ v, x v) * |J.det| * 𝔞.absNorm := by
    have : mat (fun σ => radius x (.mk σ)) 1 b =
        diagonal (fun σ => radius x (.mk σ)) * (J * (b₀.toMatrix (Subtype.val ∘ bI)).map Int.cast) := by
      ext σ i
      rw [diagonal_mul]
      change radius x (.mk σ) * _ = _
      have := congrArg (fun a : 𝓞 K => coords 1 1 (a : K) σ) (b₀.sum_repr (bI i))
      simp only [map_sum, map_zsmul] at this
      congr 1
      simp [coords_apply, hb, j, J, Matrix.mul_apply, Basis.toMatrix_apply, mul_comm] at this ⊢
      exact this.symm
    rw [this, det_mul, det_mul, det_diagonal, prod_places, ← Int.cast_det, ← Basis.det_apply,
      ← Ideal.natAbs_det_basis_change b₀ 𝔞 bI]
    simp [radius, ← exp_nat_mul, mul_div_cancel₀, ← exp_sum, mul_assoc]
  have F := fast_gauss (fun i : (_ : InfinitePlace K) × ℕ => form (P.σ i.1)) P.factors
  obtain ⟨S, h₁, h₂⟩ := F.poisson_matrix (hat_gauss _ P.orthogonal ▸ F.const_mul _)
    (M := mat (fun σ => radius x (.mk σ)) 1 b) (N := mat (fun σ => radius (-x) (.mk σ)) (-1) b.traceDual) (by
      ext i k
      refine (coords_dot inv _ _).trans ?_
      simp [Matrix.one_apply, apply_ite, eq_comm]) fun i => b.equivFun a₀ i
  refine ⟨S, bI.equivFun.symm.toEquiv.hasSum_iff.1 (h₁.congr_fun fun n => ?_), ?_⟩
  · have := vec (fun σ => radius x (.mk σ)) 1 b (b.equivFun a₀ + fun i => (n i : ℚ))
    have e : b.equivFun.symm (fun i => (n i : ℚ)) = j (bI.equivFun.symm n) := by simp [hb, Int.cast_smul_eq_zsmul]
    simp only [Pi.add_apply, Rat.cast_add, Rat.cast_intCast, b.equivFun.symm.map_add, LinearEquiv.symm_apply_apply, e] at this
    refine .trans ?_ (congrArg _ this.symm)
    rw [P.gauss_coords x (one_pow 2)]
    simp only [Complex.ofReal_one, one_mul, Complex.re_add_im]; rfl
  have dual (y) : (∃ c ∈ 𝔟, (c : K) / δ = y) ↔ ∀ i, ∃ n : ℤ, b.traceDual.equivFun y i = n := by
    simp only [← mem_dual hδ e, Basis.equivFun_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply, hb, tr_eq_one]
    refine ⟨fun h i => h _ (bI i).2, fun h a m => ?_⟩
    choose n h using h
    refine ⟨∑ i, bI.repr ⟨a, m⟩ i * n i, ?_⟩
    rw [show (a : K) = _ from congrArg j (bI.sum_repr ⟨a, m⟩).symm]
    simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm, h]; simp
  choose n hn using fun c : 𝔟 => (dual _).1 ⟨c.1, c.2, rfl⟩
  have hc (c : 𝔟) : b.traceDual.equivFun.symm (fun i => (n c i : ℚ)) = c.1 / δ :=
    (LinearEquiv.symm_apply_eq _).2 (funext (hn c)).symm
  have bij : Function.Bijective n := ⟨fun c d k => by simpa [k, hc, hδ, -Basis.equivFun_symm_apply] using (hc c).symm, fun m => by
    obtain ⟨c, h, k⟩ := (dual (b.traceDual.equivFun.symm fun i => m i)).2 fun i => ⟨m i, by rw [LinearEquiv.apply_symm_apply]⟩
    exact ⟨⟨c, h⟩, funext fun i => by simpa only [k, LinearEquiv.apply_symm_apply, Int.cast_inj] using (hn ⟨c, h⟩ i).symm⟩⟩
  have hJ : J.det ≠ 0 := by
    let b : Basis (K →+* ℂ) ℚ K := b₀.localizationLocalization ℚ ℤ⁰ K
    refine (isUnit_det_of_left_inverse (B := (mat 1 (-1) b.traceDual)ᵀ) ?_).ne_zero
    ext i k
    refine (coords_dot (r := 1) (r' := 1) (by simp) _ _).trans ?_
    rw [show (b₀ k : K) = b k by simp [b]]
    simp [Matrix.one_apply, apply_ite, eq_comm]
  convert ((Equiv.ofBijective n bij).hasSum_iff.2 h₂).div_const (|J.det| : ℝ) using 1
  · ext c
    have v := vec (fun σ => radius (-x) (.mk σ)) (-1) b.traceDual fun i => n c i
    simp only [Rat.cast_intCast, hc] at v
    have t : (pt (n c) ⬝ᵥ fun i => (b.equivFun a₀ i : ℝ)) = Algebra.trace ℚ K (c.1 / δ * a₀) := by
      conv_rhs => rw [← b.sum_equivFun a₀]
      simp only [Basis.equivFun_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply] at hn
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hn]
      simp [dotProduct, pt, mul_comm]
    have cj (z : ℂ) : z.re + (-1 : ℝ) * z.im * Complex.I = conj z := by simp [Complex.ext_iff]
    simp only [Function.comp, Equiv.ofBijective_apply, t, hat_gauss _ P.orthogonal]
    rw [show pt (n c) = fun i => (n c i : ℝ) from rfl, v, P.gauss_coords _ (by simp)]
    simp only [cj, bell, map_prod, map_mul, map_pow, Complex.conj_ofReal, tr]; ring
  · have : ((|J.det| : ℝ) : ℂ) ≠ 0 := by simpa using hJ
    rw [det]; push_cast; field_simp

end Harmonic
end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/LFunctions/Laplace.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Complex ComplexConjugate Set

def lap (f : ℝ → ℂ) (s : ℂ) : ℂ := ∫ y : ℝ, exp (s * y) * f y

structure Decays (f : ℝ → ℂ) (σ : ℝ) : Prop where
  continuous : Continuous f
  bound : ∃ C, ∀ y, ‖f y‖ ≤ C * Real.exp (-σ * y)

variable {f : ℝ → ℂ} {σ : ℝ} {s : ℂ}

theorem Fast.exp_mul' (h : Fast f) (s : ℂ) : Fast fun y : ℝ => exp (s * y) * f y := h.exp_mul (s • ofRealCLM.toLinearMap)

theorem Fast.decays (h : Fast f) (σ : ℝ) : Decays f σ := by
  obtain ⟨C, _, k⟩ := h.bound' |σ|
  exact ⟨h.1, C, fun y => (k y).trans (by gcongr C * Real.exp ?_; simpa using le_abs_self (σ * y))⟩

theorem Decays.add (h : Decays f σ) (c : ℝ) : Decays (fun y => f (y + c)) σ := by
  obtain ⟨_, C, k⟩ := h
  exact ⟨by fun_prop, C * Real.exp (-σ * c), fun y => (k _).trans_eq (by rw [mul_add, Real.exp_add]; ring)⟩

theorem lap_add (c : ℝ) : lap (fun y => f (y + c)) s = exp (-s * c) * lap f s := by
  rw [lap, lap, ← integral_add_right_eq_self (fun y : ℝ => exp (s * y) * f y) c, ← integral_const_mul]
  congr; ext y; rw [← mul_assoc, ← exp_add]; push_cast; ring_nf

section
variable {ι : Type*} {a : ι → ℂ} {l : ι → ℝ} (h : Decays f σ) (sum : Summable fun i => ‖a i‖ * Real.exp (-σ * l i))
include h

theorem Decays.term_le : ∃ C, ∀ y i, ‖a i * f (y + l i)‖ ≤ C * Real.exp (-σ * y) * (‖a i‖ * Real.exp (-σ * l i)) :=
  h.2.imp fun C k y i => (norm_mul_le_of_le le_rfl (k _)).trans_eq (by rw [mul_add, Real.exp_add]; ring)

include sum

theorem Decays.summable (y) : Summable fun i => a i * f (y + l i) :=
  have ⟨_, k⟩ := h.term_le (a := a) (l := l); (sum.mul_left _).of_norm_bounded (k y)

theorem Decays.tsum : Decays (fun y => ∑' i, a i * f (y + l i)) σ := by
  obtain ⟨C, k⟩ := h.term_le (a := a) (l := l)
  have := h.1
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, C * ∑' i, ‖a i‖ * Real.exp (-σ * l i),
    fun y => (tsum_of_norm_bounded (sum.hasSum.mul_left _) (k y)).trans_eq (by ring)⟩
  have c : ContinuousAt (fun y => C * Real.exp (-σ * y)) y := by fun_prop
  refine ContinuousOn.continuousAt ?_ (c.eventually_le_const (lt_add_one _))
  exact continuousOn_tsum (fun i => by fun_prop) (sum.mul_left _) fun i z m =>
    (k z i).trans (mul_le_mul_of_nonneg_right m (by positivity))

end

theorem hasSum_lap {ι : Type*} [Countable ι] {a : ι → ℂ} {l : ι → ℝ} (h : Integrable fun y : ℝ => exp (s * y) * f y)
    (sum : Summable fun i => a i * exp (-s * l i)) :
    lap (fun y => ∑' i, a i * f (y + l i)) s = (∑' i, a i * exp (-s * l i)) * lap f s := by
  have := integral_tsum_of_summable_integral_norm (fun i => (h.comp_add_right (l i)).const_mul (a i * exp (-s * l i)))
    ((sum.norm.mul_right (∫ y : ℝ, ‖exp (s * y) * f y‖)).congr fun i => by
      rw [← integral_add_right_eq_self _ (l i), ← integral_const_mul]; simp only [norm_mul])
  simp only [integral_const_mul, integral_add_right_eq_self fun y : ℝ => exp (s * y) * f y, tsum_mul_right] at this
  refine .trans ?_ this.symm
  simp only [lap, ← tsum_mul_left]
  congr; ext y; congr; ext i
  rw [ofReal_add, mul_add, exp_add, neg_mul, exp_neg]; field_simp

theorem riemann {ε c : ℂ} (h : ∀ σ > 1, Decays f σ) (law : ∀ y : ℝ, c + f (-y) = ε * exp y * conj (c + f y)) :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ (∀ b, ∃ C, ∀ s, s.re ≤ b → ‖M s‖ ≤ C) ∧
      ∀ s, 1 < s.re → lap f s = M s + ε * conj (M (1 - conj s)) + ε * conj c / (s - 1) - c / s := by
  have F : Fast fun y : ℝ => f |y| := .of_large ((h 2 one_lt_two).1.comp continuous_abs) 2 fun A hA =>
    (h A (by linarith)).2.imp fun C k y => k _
  refine ⟨fun s => ∫ y in Ioi (0 : ℝ), exp (s * y) * f |y|, fun s => (F.hasDerivAt ofRealCLM.toLinearMap _ s).differentiableAt,
    fun b => ⟨_, fun s le => norm_integral_le_of_norm_le (F.exp_mul' b).integrable.norm.restrict ?_⟩, fun s hs => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    simp only [norm_mul, norm_exp, re_mul_ofReal, ofReal_re]; gcongr
  have i (s) : IntegrableOn (fun y : ℝ => exp (s * y) * f |y|) (Ioi 0) := (F.exp_mul' s).integrable.restrict
  have i₁ := ((conjCLE.toContinuousLinearMap.integrable_comp (i (1 - conj s))).const_mul ε)
  have i₂ := (integrableOn_exp_mul_complex_Ioi (a := 1 - s) (by simpa) 0).const_mul (ε * conj c)
  have i₃ := (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul c
  have r : EqOn (fun y : ℝ => exp (s * y) * f |y|) (fun y => exp (s * y) * f y) (Ioi 0) := fun y (h : 0 < y) => by
    simp only [abs_of_pos h]
  have l : EqOn (fun y : ℝ => ε * conj (exp ((1 - conj s) * y) * f |y|) + ε * conj c * exp ((1 - s) * y) - c * exp (-s * y))
      (fun y => exp (s * (-y : ℝ)) * f (-y)) (Ioi 0) := fun y (h : 0 < y) => by
    simp [abs_of_pos h, eq_sub_of_add_eq' (law y), ← exp_conj, sub_mul, exp_sub, exp_neg]; ring
  have il : IntegrableOn (fun y : ℝ => exp (s * y) * f y) (Iic 0) := by
    have := IntegrableOn.congr_fun ((i₁.add i₂).sub i₃) l measurableSet_Ioi
    rw [integrableOn_Iic_iff_integrableOn_Iio]; simpa using this.comp_neg
  have := integral_comp_neg_Ioi 0 fun y : ℝ => exp (s * y) * f y
  rw [neg_zero, ← setIntegral_congr_fun measurableSet_Ioi l] at this
  rw [lap, ← intervalIntegral.integral_Iic_add_Ioi il ((i s).congr_fun r measurableSet_Ioi), ← this,
    ← setIntegral_congr_fun measurableSet_Ioi r, integral_sub (by exact i₁.add i₂) i₃, integral_add (by exact i₁) i₂]
  simp only [integral_const_mul, integral_conj]
  rw [integral_exp_mul_complex_Ioi (by simpa), integral_exp_mul_complex_Ioi (by simp; linarith), ← neg_sub s 1]
  simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]; ring

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/LFunctions/VerticalIntegrals.lean
section
noncomputable section
private abbrev valueSlope (Q : ℂ → ℂ) (ρ : ℂ) := dslope Q ρ
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set Filter Topology MeasureTheory
open scoped Real FourierTransform

variable {f g : ℂ → ℂ} {a b σ : ℝ}

def vert (f : ℂ → ℂ) (σ y : ℝ) : ℂ := (∫ t : ℝ, exp ((σ + t * I) * y) * f (σ + t * I)) / (2 * π)

theorem vert_congr (h : ∀ s : ℂ, s.re = σ → f s = g s) (y) : vert f σ y = vert g σ y := by simp [vert, h]

theorem vert_mul (c : ℂ) (y) : vert (fun s => c * f s) σ y = c * vert f σ y := by
  simp only [vert, mul_left_comm _ c, integral_const_mul, mul_div_assoc]

theorem integrable_vert (h : Integrable fun t : ℝ => f (σ + t * I)) (y : ℝ) :
    Integrable fun t : ℝ => exp ((σ + t * I) * y) * f (σ + t * I) :=
  h.bdd_mul (c := Real.exp (σ * y)) (by fun_prop) (by simp [norm_exp])

theorem vert_add (h : Integrable fun t : ℝ => f (σ + t * I)) (k : Integrable fun t : ℝ => g (σ + t * I)) (y) :
    vert (fun s => f s + g s) σ y = vert f σ y + vert g σ y := by
  simp only [vert, mul_add, integral_add (integrable_vert h y) (integrable_vert k y), add_div]

theorem norm_vert_le (f σ) : ∃ C, ∀ y, ‖vert f σ y‖ ≤ C * Real.exp (σ * y) := by
  refine ⟨(∫ t : ℝ, ‖f (σ + t * I)‖) / ‖(2 * π : ℂ)‖, fun y => ?_⟩
  rw [vert, norm_div, div_mul_eq_mul_div, ← integral_mul_const]; gcongr
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_exp, mul_comm])

set_option maxHeartbeats 2400000 in
theorem vert_lap {f : ℝ → ℂ} (c : Continuous f) (i : Integrable fun y : ℝ => exp (σ * y) * f y)
    (j : Integrable fun t : ℝ => lap f (σ + t * I)) (y) : vert (lap f) σ y = f (-y) := by
  have e : 𝓕 (fun y : ℝ => exp (σ * y) * f y) = fun t => lap f (σ + (-(2 * π) * t : ℝ) * I) := by
    ext t; simp only [Real.fourier_real_eq_integral_exp_smul, lap, smul_eq_mul, ← mul_assoc, ← exp_add]
    congr; ext; push_cast; ring_nf
  have := i.fourierInv_fourier_eq (e ▸ j.comp_mul_left' (by simp)) (v := -y) (by fun_prop)
  have s := Measure.integral_comp_mul_left (fun t : ℝ => exp ((σ + t * I) * y) * lap f (σ + t * I)) (-(2 * π))
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos, real_smul, ofReal_inv, inv_mul_eq_div, ofReal_mul, ofReal_ofNat] at s
  apply mul_left_cancel₀ (exp_ne_zero (σ * (-y : ℝ)))
  rw [← this, e, vert, ← s, Real.fourierInv_eq', ← integral_const_mul]
  congr; ext t; simp only [smul_eq_mul, ← mul_assoc, ← exp_add]; congr 2; simp; ring

theorem hasSum_vert {c : ℕ → ℂ} (z : c 0 = 0) (s : LSeriesSummable c σ) (i : Integrable fun t : ℝ => f (σ + t * I)) (y : ℝ) :
    HasSum (fun n => c n * vert f σ (y - Real.log n)) (vert (fun s => LSeries c s * f s) σ y) := by
  have e (n : ℕ) (s : ℂ) : c n * (exp (s * (y - Real.log n : ℝ)) * f s) = LSeries.term c s n * (exp (s * y) * f s) := by
    obtain rfl | h := eq_or_ne n 0
    · simp [z]
    rw [LSeries.term_of_ne_zero h, cpow_def_of_ne_zero (by simpa), ofReal_sub, mul_sub, exp_sub]; push_cast; ring_nf
  have := hasSum_integral_of_summable_integral_norm (fun n => (integrable_vert i (y - Real.log (n : ℕ))).const_mul (c n))
    ((s.norm.mul_right (∫ t : ℝ, ‖exp ((σ + t * I) * y) * f (σ + t * I)‖)).congr fun n => by
      simp only [e, ← integral_const_mul]; simp [LSeries.norm_term_eq])
  simp only [integral_const_mul] at this
  simpa only [vert, mul_div_assoc, e, tsum_mul_right, LSeries, mul_left_comm (exp _)] using this.div_const (2 * π)

structure Thin (f : ℂ → ℂ) (a b : ℝ) : Prop where
  differentiable : DifferentiableOn ℂ f (re ⁻¹' Icc a b)
  far : ∃ C T, ∀ s : ℂ, s.re ∈ Icc a b → T ≤ |s.im| → ‖f s‖ * (1 + |s.im|) ^ (3 / 2 : ℝ) ≤ C

theorem Thin.of_sq (d : DifferentiableOn ℂ f (re ⁻¹' Icc a b)) (u v : ℂ) {C : ℝ}
    (h : ∀ s : ℂ, s.re ∈ Icc a b → ‖f s * ((s - u) * (s - v))‖ ≤ C * √(1 + |s.im|)) : Thin f a b := by
  refine ⟨d, 4 * C, 2 * ‖u‖ + 2 * ‖v‖ + 1, fun s m l => ?_⟩
  have x : 1 + |s.im| ≤ 2 * ‖s - u‖ := by linarith [abs_im_le_norm s, norm_sub_norm_le s u, norm_nonneg v]
  have y : 1 + |s.im| ≤ 2 * ‖s - v‖ := by linarith [abs_im_le_norm s, norm_sub_norm_le s v, norm_nonneg u]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < √(1 + |s.im|))
  calc _ = ‖f s‖ * ((1 + |s.im|) * (1 + |s.im|)) := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num [sq]
    _ ≤ ‖f s‖ * (2 * ‖s - u‖ * (2 * ‖s - v‖)) := by gcongr
    _ ≤ _ := by have := h s m; simp only [norm_mul] at this; linarith

theorem Thin.bound (h : Thin f a b) : ∃ C, ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C * (1 + ‖t‖) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, T, k⟩ := h.2
  obtain ⟨C, k⟩ := bounded_of_far (g := fun s => ‖f s‖ * (1 + |s.im|) ^ (3 / 2 : ℝ))
    (h.1.continuousOn.norm.mul (.rpow_const (by fun_prop) (by norm_num))) k
  refine ⟨C, fun σ m t => ?_⟩
  rw [Real.rpow_neg (by positivity), le_mul_inv_iff₀ (by positivity)]
  simpa using k (σ + t * I) (by simpa)

theorem Thin.integrable (h : Thin f a b) (m : σ ∈ Icc a b) : Integrable fun t : ℝ => f (σ + t * I) :=
  have ⟨C, k⟩ := h.bound
  ((integrable_one_add_norm (by norm_num)).const_mul C).mono'
    (h.1.continuousOn.comp_continuous (f := fun t : ℝ => σ + t * I) (by fun_prop) (by simpa)).aestronglyMeasurable (.of_forall (k σ m))

theorem Thin.shift (h : Thin f a b) (le : a ≤ b) (y : ℝ) : vert f a y = vert f b y := by
  have h : Thin (fun s => exp (s * y) * f s) a b := ⟨.mul (by fun_prop) h.1, by
    obtain ⟨C, T, k⟩ := h.2
    obtain ⟨B, l⟩ := isCompact_Icc.bddAbove_image (f := fun σ => Real.exp (σ * y)) (K := Icc a b) (by fun_prop)
    refine ⟨|B| * C, T, fun s m t => ?_⟩
    rw [norm_mul, mul_assoc, norm_exp, re_mul_ofReal]
    exact mul_le_mul ((l ⟨_, m, rfl⟩).trans (le_abs_self _)) (k s m t) (by positivity) (by positivity)⟩
  obtain ⟨C, k⟩ := h.bound
  have z : Tendsto (fun T : ℝ => ∫ x in a..b, exp ((x + T * I) * y) * f (x + T * I)) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const fun x m =>
      k x (Ioc_subset_Icc_self (uIoc_of_le le ▸ m)) T) <| by
      simpa using (((tendsto_rpow_neg_atTop (y := 3 / 2) (by simp)).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ)))).const_mul C).mul_const |b - a|
  have v {σ} (m : σ ∈ Icc a b) := (intervalIntegral_tendsto_integral (h.integrable m) tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have := tendsto_nhds_unique ((((((z.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot).sub
    (z.mono_left atTop_le_cocompact)).add (v ⟨le, le_rfl⟩)).sub (v ⟨le_rfl, le⟩)).congr fun T =>
      integral_boundary_rect_eq_zero_of_differentiableOn _ ⟨a, -T⟩ ⟨b, T⟩ (h.1.mono fun s m => uIcc_of_le le ▸ m.1)) tendsto_const_nhds
  rw [sub_self, zero_add, sub_eq_zero] at this
  exact congrArg (· / _) (mul_left_cancel₀ I_ne_zero this).symm

theorem thin_poles {u v : ℂ} (hu : u.re < σ) (hv : v.re < σ) : Thin (fun s => ((s - u) * (s - v))⁻¹) σ σ :=
  .of_sq (.inv (by fun_prop) fun s m => by simp [sub_eq_zero]; grind) u v (C := 1) fun s _ => by
    rw [norm_mul, norm_inv]; exact inv_mul_le_one.trans (by simp)

theorem vert_poles {u v : ℂ} (hu : u.re < σ) (hv : v.re < σ) (y : ℝ) :
    (u - v) * vert (fun s => ((s - u) * (s - v))⁻¹) σ y = exp (u * (max y 0 : ℝ)) - exp (v * (max y 0 : ℝ)) := by
  let f (y : ℝ) := exp (u * (max (-y) 0 : ℝ)) - exp (v * (max (-y) 0 : ℝ))
  have e (s : ℂ) : (fun y : ℝ => exp (s * y) * f y) = (Iic 0).indicator fun y : ℝ => exp ((s - u) * y) - exp ((s - v) * y) := by
    ext y; obtain h | h := le_or_gt y 0
    · simp [f, h, mul_sub, ← exp_add]; ring_nf
    · simp [f, h, h.le]
  have i {s u : ℂ} (h : u.re < s.re) := integrableOn_exp_mul_complex_Iic (a := s - u) (by simpa) 0
  have l (s : ℂ) (h : s.re = σ) : lap f s = (u - v) * ((s - u) * (s - v))⁻¹ := by
    subst h
    rw [lap, e, integral_indicator measurableSet_Iic, integral_sub (i hu) (i hv), integral_exp_mul_complex_Iic (by simpa),
      integral_exp_mul_complex_Iic (by simpa)]
    have : s - u ≠ 0 := ne_zero_of_re_pos (by simpa)
    have : s - v ≠ 0 := ne_zero_of_re_pos (by simpa)
    simp only [ofReal_zero, mul_zero, exp_zero]; field_simp; ring
  rw [← vert_mul, ← vert_congr l, vert_lap (by fun_prop) (e σ ▸ ((i hu).sub (i hv)).integrable_indicator measurableSet_Iic)]
  · simp [f]
  · exact (((thin_poles hu hv).integrable ⟨le_rfl, le_rfl⟩).const_mul _).congr (.of_forall fun t => (l _ (by simp)).symm)

theorem Mild.gauss_le (h : Mild f) (a b A : ℝ) : ∃ C, ∀ s : ℂ, s.re ∈ Icc a b → ‖cexp (s ^ 2) * f s‖ ≤ C * Real.exp (-A * |s.im|) := by
  obtain ⟨C, c, k⟩ := h.2 (|a| + |b|)
  refine ⟨Real.exp ((|a| + |b|) ^ 2 + C * (1 + (|a| + |b|)) + (A + C) ^ 2 / 4), fun s m => ?_⟩
  have m : |s.re| ≤ |a| + |b| := by grind
  refine (norm_mul_le_of_le (norm_exp _).le (k s m)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, sq, mul_re]
  linarith [mul_le_mul_of_nonneg_left ((norm_le_abs_re_add_abs_im s).trans (add_le_add_left m _)) c,
    sq_nonneg (|s.im| - (A + C) / 2), sq_abs s.im, sq_abs s.re, pow_le_pow_left₀ (abs_nonneg _) m 2]

theorem Mild.thin (h : Mild f) (a b : ℝ) : Thin (fun s => cexp (s ^ 2) * f s) a b := by
  obtain ⟨C, k⟩ := (h.mul (id.mul id)).gauss_le a b 0
  refine .of_sq (.mul (by fun_prop) h.1.differentiableOn) 0 0 (C := |C|) fun s m => ?_
  exact le_trans (by simpa [mul_assoc] using k s m) ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp)))

def verticalIntegrand (f : ℂ → ℂ) : ℝ → ℂ := vert (fun s => exp (s ^ 2) * f s) 0

theorem Mild.verticalIntegrand_eq_vert (h : Mild f) (σ y) : verticalIntegrand f y = vert (fun s => cexp (s ^ 2) * f s) σ y :=
  (le_total 0 σ).elim ((h.thin _ _).shift · y) fun l => ((h.thin _ _).shift l y).symm

set_option maxHeartbeats 2400000 in
theorem Mild.hasDerivAt_damp_of_mild (h : Mild f) (y : ℝ) : HasDerivAt (verticalIntegrand f) (verticalIntegrand (fun s => s * f s) y) y := by
  have := h.1.continuous
  have F : Fast fun t : ℝ => cexp ((t * I) ^ 2) * f (t * I) := ⟨by fun_prop, fun A =>
    (h.gauss_le 0 0 A).imp fun C k t => by simpa using k (t * I)⟩
  convert (F.hasDerivAt (μ := volume) (I • ofRealCLM.toLinearMap) univ y).comp_ofReal.div_const (2 * π : ℂ) using 1
  · ext y; simp [verticalIntegrand, vert]; congr; ext; ring_nf
  · simp [verticalIntegrand, vert]; congr; ext; ring_nf

theorem Mild.fast_damp_of_mild (h : Mild f) : Fast (verticalIntegrand f) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_damp_of_mild y).continuousAt, fun A => ?_⟩
  choose C k using norm_vert_le fun s => cexp (s ^ 2) * f s
  simp only [← h.verticalIntegrand_eq_vert] at k
  refine ⟨max (C A) (C (-A)), fun y => ?_⟩
  obtain l | l := le_total y 0
  · exact (k A y).trans (by rw [Real.norm_of_nonpos l, neg_mul_neg]; gcongr; simp)
  · exact (k (-A) y).trans (by rw [Real.norm_of_nonneg l]; gcongr; simp)

theorem Mild.residue (h : Mild f) {ρ : ℂ} (lt : ρ.re < 2) :
    ∃ C, ∀ y ≥ (0 : ℝ), ‖(ρ + 1) * (vert (fun s => cexp (s ^ 2) * f s / (s - ρ)) 2 y - cexp (ρ ^ 2) * f ρ * cexp (ρ * y))‖ ≤ C := by
  let Q (s) := cexp (s ^ 2) * (f s * (s - -1))
  obtain ⟨B, k⟩ := (h.mul (id.sub (const (-1)))).gauss_le 0 2 0
  have ne {s : ℂ} (h : 0 ≤ s.re) : s - -1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have := h.1
  have dQ : Differentiable ℂ Q := by unfold Q; fun_prop
  let R (s : ℂ) := valueSlope Q ρ s / (s - -1)
  let P (s : ℂ) := ((s - ρ) * (s - -1))⁻¹
  have dR : DifferentiableOn ℂ R (re ⁻¹' Icc 0 2) :=
    (entire_dslope dQ ρ).differentiableOn.div (s := re ⁻¹' Icc 0 2) (d := fun s => s - -1)
      ((differentiable_id.sub_const (-1 : ℂ)).differentiableOn) fun s m => ne m.1
  have T : Thin R 0 2 :=
    .of_sq dR ρ (-1) (C := |B + ‖Q ρ‖|) fun s m => by
      unfold R
      unfold valueSlope; rw [mul_left_comm, div_mul_cancel₀ _ (ne m.1), ← smul_eq_mul, sub_smul_dslope]
      exact (norm_sub_le_of_le ((k s m).trans_eq (by simp)) le_rfl).trans
        ((le_abs_self (B + _)).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp)))
  obtain ⟨C, l⟩ := norm_vert_le R 0
  have m : (-1 : ℂ).re < 2 := by norm_num
  refine ⟨‖ρ + 1‖ * C + ‖Q ρ‖ * 1, fun y hy => ?_⟩
  have p := vert_poles lt m y
  rw [max_eq_left hy] at p
  have split : vert (fun s => cexp (s ^ 2) * f s / (s - ρ)) 2 y = vert R 0 y + Q ρ * vert P 2 y := by
    have i := T.integrable (σ := 2) (by simp)
    have j := ((thin_poles lt m).integrable (σ := 2) (by simp)).const_mul (Q ρ)
    rw [T.shift zero_le_two, ← vert_mul, ← vert_add (f := R) (g := fun s => Q ρ * P s) i j]
    apply vert_congr
    intro s e
    have n : s ≠ ρ := fun eq => lt.ne (by rw [← eq, e])
    have h₁ := sub_ne_zero.2 n
    have h₂ := ne (s := s) (by simp [e])
    unfold R P
    unfold valueSlope; rw [dslope_of_ne _ n, slope_def_field]
    simp only [Q]
    field_simp
    ring
  have normR : ‖vert R 0 y‖ ≤ C := by simpa using l y
  have normE : ‖cexp (-1 * y)‖ ≤ 1 := by simpa [norm_exp]
  have alg (r a b q t u v : ℂ) (hp : (r - -1) * b = u - v) (hq : q = t * (r - -1)) :
      (r + 1) * (a + q * b - t * u) = (r + 1) * a - q * v := by
    subst q
    linear_combination t * (r - -1) * hp
  rw [split, alg ρ (vert R 0 y) (vert P 2 y) (Q ρ) (cexp (ρ ^ 2) * f ρ) _ _ p (by unfold Q; ring)]
  exact norm_sub_le_of_le (norm_mul_le_of_le le_rfl normR) (norm_mul_le_of_le le_rfl normE)

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/LFunctions/Perron.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set MeasureTheory
open scoped Real

variable {c : ℕ → ℂ} {G : ℂ → ℂ} {m : ℂ} {σ δ M X : ℝ}

set_option maxHeartbeats 800000 in
theorem hasSum_riesz (z : c 0 = 0) (sum : LSeriesSummable c 2) (le : σ ≤ 2) (T : Thin (fun s => G s / (s * (s + 1))) σ 2)
    (e : ∀ s : ℂ, s.re = 2 → LSeries c s = m * s / (s - 1) + G s) (h : 1 ≤ X) :
    HasSum (fun n => c n * (max (X - n) 0 : ℝ))
      (m * (X ^ 2 - 1) / 2 + X * vert (fun s => G s / (s * (s + 1))) σ (Real.log X)) := by
  have a : (0 : ℂ).re < 2 := by simp
  have b : (-1 : ℂ).re < 2 := by norm_num
  have d : (1 : ℂ).re < 2 := by simp
  have pos : 0 < X := by linarith
  have x : (X : ℂ) ≠ 0 := mod_cast pos.ne'
  convert (hasSum_vert (σ := 2) (f := fun s => ((s - 0) * (s - -1))⁻¹) z sum ((thin_poles a b).integrable ⟨le_rfl, le_rfl⟩) (Real.log X)).mul_left (X : ℂ) using 1
  · ext n
    obtain rfl | p := n.eq_zero_or_pos
    · simp [z]
    have p : (0 : ℝ) < n := mod_cast p
    have v := vert_poles a b (Real.log X - Real.log n)
    rw [zero_sub, neg_neg, one_mul] at v
    rw [v]
    obtain l | l := le_total X n
    · rw [max_eq_right (sub_nonpos.2 l), max_eq_right (sub_nonpos.2 (Real.log_le_log pos l))]; simp
    · rw [max_eq_left (sub_nonneg.2 l), max_eq_left (sub_nonneg.2 (Real.log_le_log p l)), neg_one_mul, exp_neg, ← ofReal_exp,
        Real.exp_sub, Real.exp_log p, Real.exp_log pos]
      simp; field_simp
  have v := vert_poles d b (Real.log X)
  rw [max_eq_left (Real.log_nonneg h), one_mul, neg_one_mul, exp_neg, ← ofReal_exp, Real.exp_log pos] at v
  let P (s : ℂ) := ((s - 1) * (s - -1))⁻¹
  let R (s : ℂ) := G s / (s * (s + 1))
  have split : vert (fun s => LSeries c s * ((s - 0) * (s - -1))⁻¹) 2 (Real.log X) =
      m * vert P 2 (Real.log X) + vert R σ (Real.log X) := by
    have i := ((thin_poles d b).integrable (σ := 2) ⟨le_rfl, le_rfl⟩).const_mul m
    have j := T.integrable (σ := 2) ⟨le, le_rfl⟩
    change _ = _ + vert (fun s => G s / (s * (s + 1))) σ _
    rw [T.shift le, ← vert_mul, ← vert_add (f := fun s => m * P s) (g := R) i j]
    apply vert_congr
    intro s k
    have : s ≠ 0 := ne_zero_of_re_pos (by simp [k])
    have : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp [k])
    unfold R P
    rw [e s k, sub_zero, sub_neg_eq_add]; field_simp
  have alg (u t w : ℂ) (hu : u ≠ 0) (hv : (1 - -1) * t = u - u⁻¹) :
      m * (u ^ 2 - 1) / 2 + u * w = u * (m * t + w) := by
    linear_combination -m * u / 2 * hv + m / 2 * mul_inv_cancel₀ hu
  rw [split]
  exact alg X (vert P 2 (Real.log X)) (vert R σ (Real.log X)) x v

theorem norm_exp_sub_le {z : ℂ} {θ : ℝ} (h : z.re ≤ 0) (p : 0 ≤ θ) (l : θ ≤ 1) : ‖1 - exp z‖ ≤ 2 * ‖z‖ ^ θ := by
  rw [norm_sub_rev]
  obtain k | k := le_total ‖z‖ 1
  · exact (norm_exp_sub_one_le k).trans (by gcongr; exact Real.self_le_rpow_of_le_one (norm_nonneg _) k l)
  · exact (norm_sub_le_of_le ((norm_exp z).trans_le (Real.exp_le_one_iff.2 h)) norm_one.le).trans
      (by linarith [Real.one_le_rpow k p])

theorem perron (pos : 0 < δ) (le : δ ≤ 1 / 2) : ∃ C ≥ 0, ∀ {c : ℕ → ℂ} {G : ℂ → ℂ} {m : ℂ} {σ M : ℝ}, c 0 = 0 →
    LSeriesSummable c 2 → σ ∈ Icc (1 / 2) 2 → DifferentiableOn ℂ G (re ⁻¹' Icc σ 2) →
    (∀ s : ℂ, s.re ∈ Icc σ 2 → ‖G s‖ ≤ M * (1 + |s.im|) ^ δ) → (∀ s : ℂ, s.re = 2 → LSeries c s = m * s / (s - 1) + G s) →
    ∀ x : ℕ, 0 < x → ‖∑ n ∈ Finset.Icc 1 x, c n - m * (x + 1 / 2)‖ ≤ C * (M * (x + 1 : ℝ) ^ (σ + 2 * δ)) := by
  refine ⟨(∫ t : ℝ, 18 * 6 ^ (1 - 2 * δ) * (1 + ‖t‖) ^ (-(1 + δ))) / ‖(2 * π : ℂ)‖, by positivity,
    fun {c G m σ M} z sum hσ d b e x hx => ?_⟩
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (b 2 (by simpa using hσ.2))
  have ne {s : ℂ} (h : σ ≤ s.re) : s * (s + 1) ≠ 0 :=
    mul_ne_zero (ne_zero_of_re_pos (by linarith [hσ.1])) (ne_zero_of_re_pos (by simp; linarith [hσ.1]))
  have T : Thin (fun s => G s / (s * (s + 1))) σ 2 := .of_sq (d.div (by fun_prop) fun s k => ne k.1) 0 (-1) (C := M) fun s k => by
    rw [sub_zero, sub_neg_eq_add, div_mul_cancel₀ _ (ne k.1), Real.sqrt_eq_rpow]
    exact (b s k).trans (by gcongr; simp)
  have x1 : (1 : ℝ) ≤ x := mod_cast hx
  have S := (hasSum_riesz z sum hσ.2 T e (X := x + 1) (by simp)).sub (hasSum_riesz z sum hσ.2 T e x1)
  rw [((Finset.Icc 1 x).hasSum c).unique (hasSum_subtype_iff_indicator.2 (S.congr_fun fun n => ?_))]
  swap
  · obtain rfl | p := n.eq_zero_or_pos
    · simp [z]
    obtain l | l := le_or_gt n x
    · have : (n : ℝ) ≤ x := mod_cast l
      rw [indicator_of_mem (by simp; omega), max_eq_left (by linarith), max_eq_left (by linarith)]; push_cast; ring
    · have : (x + 1 : ℝ) ≤ n := mod_cast l
      rw [indicator_of_notMem (by simp; omega), max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
  have i (X : ℝ) := (integrable_vert (f := fun s => G s / (s * (s + 1))) (T.integrable ⟨le_rfl, hσ.2⟩) (Real.log X)).const_mul (X : ℂ)
  rw [show ∀ A B : ℂ, m * (((x + 1 : ℝ) : ℂ) ^ 2 - 1) / 2 + A - (m * (((x : ℝ) : ℂ) ^ 2 - 1) / 2 + B) - m * (x + 1 / 2) = A - B by
    intros; push_cast; ring, vert, vert, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i _) (i _), norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le (((integrable_one_add_norm (by simpa)).const_mul _).mul_const _)
    (.of_forall fun t => ?_)) (norm_nonneg _)
  obtain ⟨s, rfl, rfl, hs⟩ : ∃ s : ℂ, s.re = σ ∧ s.im = t ∧ σ + t * I = s := ⟨_, by simp, by simp, rfl⟩
  rw [hs, Real.norm_eq_abs]
  have u : 0 < 1 + |s.im| := by positivity
  have X : (0 : ℝ) < x + 1 := by positivity
  have g₀ : Real.log x ≤ Real.log (x + 1) := by gcongr; simp
  have g₁ : Real.log (x + 1) - Real.log x ≤ 2 / (x + 1) := by
    rw [← Real.log_div X.ne' (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) X]; linarith
  have low {w : ℂ} (h : 1 / 2 ≤ w.re) : (1 + |w.im|) / 3 ≤ ‖w‖ := by linarith [re_le_norm w, abs_im_le_norm w]
  have low' : (1 + |s.im|) / 3 ≤ ‖s + 1‖ := by simpa using low (w := s + 1) (by simp; linarith [hσ.1])
  have up : ‖s + 1‖ ≤ 3 * (1 + |s.im|) := (norm_le_abs_re_add_abs_im _).trans (by simp; grind)
  calc _ = ‖exp ((s + 1) * Real.log (x + 1))‖ * ‖1 - exp (-((s + 1) * (Real.log (x + 1) - Real.log x : ℝ)))‖ *
        (‖G s‖ / (‖s‖ * ‖s + 1‖)) := by
        simp only [← norm_mul, ← norm_div]
        rw [mul_one_sub, ← exp_add, ofReal_sub, mul_sub, neg_sub, add_sub_cancel, add_one_mul, add_one_mul, exp_add, exp_add,
          ← ofReal_exp, ← ofReal_exp, Real.exp_log X, Real.exp_log (by positivity)]
        congr 1; ring
    _ ≤ (x + 1 : ℝ) ^ (s.re + 1) * (2 * (3 * (1 + |s.im|) * (2 / (x + 1))) ^ (1 - 2 * δ)) *
        (M * (1 + |s.im|) ^ δ / ((1 + |s.im|) / 3 * ((1 + |s.im|) / 3))) := by
        gcongr ?_ * ?_ * (?_ / (?_ * ?_))
        · rw [norm_exp, re_mul_ofReal, Real.rpow_def_of_pos X, mul_comm]; rfl
        · refine (norm_exp_sub_le (θ := 1 - 2 * δ) ?_ (by linarith) (by linarith)).trans ?_
          · rw [neg_re, re_mul_ofReal, neg_nonpos]; exact mul_nonneg (by simp; linarith [hσ.1]) (by linarith)
          rw [norm_neg, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 g₀)]
          gcongr 2 * (?_ * ?_) ^ _; linarith
        exacts [b s ⟨le_rfl, hσ.2⟩, low hσ.1]
    _ = _ := by
        generalize 1 + |s.im| = w at u; generalize (x + 1 : ℝ) = y at X
        rw [show 3 * w * (2 / y) = 6 * w / y by ring, Real.div_rpow (by positivity) X.le, Real.mul_rpow (by simp) u.le, Real.rpow_neg u.le]
        simp only [two_mul δ, Real.rpow_add u, Real.rpow_add X, Real.rpow_sub u, Real.rpow_sub X, Real.rpow_one]
        field_simp; ring

end GaussianFoundations.HeckeCharacters₂
end
end

-- Places/Lattice/Pairs.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X Y X' Y' U : L.Sheaf Unit} {F : L.Sheaf ι}
  {G : L.Sheaf κ} {H : L.Sheaf μ}

theorem prod_fst {L : Lin} (X : L.Sub ι) (Y : L.Sub κ) : (X.prod Y).comap .inl = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem prod_snd {L : Lin} (X : L.Sub ι) (Y : L.Sub κ) : (X.prod Y).comap .inr = Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem apart_prod : Sheaf.Apart F (G.prod H) ↔ Sheaf.Apart F G ∧ Sheaf.Apart F H := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => Sheaf.Apart.symm ((ApartFrom F).prod h.1.symm h.2.symm)⟩
  exacts [prod_fst G H ▸ Sheaf.Apart.symm ((ApartFrom F).comap h.symm), prod_snd G H ▸ Sheaf.Apart.symm ((ApartFrom F).comap h.symm)]

theorem prod_apart : Sheaf.Apart (G.prod H) F ↔ Sheaf.Apart G F ∧ Sheaf.Apart H F := by simp only [apart_comm (G := F), apart_prod]
theorem apart_sat (h : Sheaf.Apart F G) : Sheaf.Apart F (sheaf (sat G)) := h.imp fun _ h => ⟨h.1, lies_sheaf (Lies.on_sat h.2)⟩
theorem apart_map (f : Mat κ μ) (h : Sheaf.Apart F G) : Sheaf.Apart F (G.map f) := .symm ((ApartFrom F).map h.symm)
theorem apart_comap (f : Mat μ κ) (h : Sheaf.Apart F G) : Sheaf.Apart F (G.comap f) := .symm ((ApartFrom F).comap h.symm)

theorem exists_move_both (h : Sheaf.Apart F G) {g g'} (k : Sheaf.Apart (move g F) (move g' G)) : ∃ e, move e F = move g F ∧ move e G = move g' G := by
  suffices ∀ g, Sheaf.Apart F (move g G) → ∃ e, move e F = F ∧ move e G = move g G by
    obtain ⟨e, a, b⟩ := this (g⁻¹ * g') (by simpa [move_mul] using k.move g⁻¹)
    exact ⟨g * e, by simp [move_mul, a, b]⟩
  intro g ⟨S', a', b'⟩
  obtain ⟨S, T, c, c', d, a, b⟩ := h.exists_countable
  have b' : Lies (g ⁻¹' S'ᶜ) G := by simpa [Equiv.image_symm_eq_preimage] using Lies.image b' g⁻¹
  classical
  let A := S ∩ S'
  let B := T ∩ g ⁻¹' S'ᶜ
  have d : Disjoint A B := d.mono Set.inter_subset_left Set.inter_subset_left
  have : Countable ↥(A ∪ B) := ((c.mono Set.inter_subset_left).union (c'.mono Set.inter_subset_left)).to_subtype
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt (s := A ∪ B) ⟨fun s => if s.1 ∈ A then s.1 else g s, fun ⟨s, hs⟩ ⟨t, ht⟩ e => by
    have := g.injective (a₁ := s) (a₂ := t)
    simp only [A, B] at *; grind⟩ (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  exact ⟨e, Lies.fixed (Lies.inter a a') fun s h => (he ⟨s, .inl h⟩).trans (ite_eq_left h),
    Lies.congr (Lies.inter b b') fun s h => (he ⟨s, .inr h⟩).trans (ite_eq_right (d.notMem_of_mem_right h))⟩

structure IsLat (Y X : L.Sheaf Unit) : Prop where
  le : Y ≤ X
  sat_eq : sat Y = sat X
  pos : 0 < rk (sat X)

namespace IsLat

theorem top : IsLat (⊤ : L.Sheaf Unit) ⊤ := ⟨le_rfl, rfl, by simp⟩
theorem hi (h : IsLat Y X) : IsLat X X := ⟨le_rfl, rfl, h.pos⟩
theorem lo (h : IsLat Y X) : IsLat Y Y := ⟨le_rfl, rfl, h.sat_eq ▸ h.pos⟩
theorem move (h : IsLat Y X) (g) : IsLat (move g Y) (move g X) := ⟨by simp [h.le], by simp [h.sat_eq], by simp [h.pos]⟩
theorem sup (h : IsLat Y X) (k : IsLat Y' X) : IsLat (Y ⊔ Y') X := ⟨sup_le h.le k.le, by simp [h.sat_eq, k.sat_eq], h.pos⟩
theorem inf (h : IsLat Y X) (k : IsLat Y' X) : IsLat (Y ⊓ Y') X := ⟨inf_le_left.trans h.le, by simp [h.sat_eq, k.sat_eq], h.pos⟩
theorem upper (h : IsLat Y X) (l : Y ≤ U) (k : U ≤ X) : IsLat U X := ⟨k, (sat.mono k).antisymm (h.sat_eq ▸ sat.mono l), h.pos⟩

theorem lower (h : IsLat Y X) (l : Y ≤ U) (k : U ≤ X) : IsLat Y U :=
  ⟨l, h.sat_eq.trans (h.upper l k).sat_eq.symm, (h.upper l k).lo.pos⟩

theorem sub (h : IsLat Y X) (k : IsLat Y' X) : IsLat (Y ⊓ Y') Y' := (h.inf k).lower inf_le_right k.le

theorem mul (h : IsLat Y X) (k : IsLat Y' X') (a : Sheaf.Apart Y Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart X Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
    (c : Sheaf.Apart X X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) : IsLat (Y * Y') (X * X') :=
  ⟨(b.mul_le_mul_left h.le).trans (c.mul_le_mul_right k.le), by rw [sat_mul a, sat_mul c, h.sat_eq, k.sat_eq], rk_mul c ▸ mul_pos h.pos k.pos⟩

end IsLat

variable (L) in
def copies : Setoid {p : L.Sheaf Unit × L.Sheaf Unit // IsLat p.1 p.2} where
  r p q := ∃ g, move g p.1.1 = q.1.1 ∧ move g p.1.2 = q.1.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨g, a, b⟩ => ⟨g⁻¹, by simp [← a, ← b]⟩, fun ⟨g, a⟩ ⟨h, b⟩ => ⟨h * g, by simp [move_mul, a, b]⟩⟩

variable (L) in
def Lat : Type := Quotient (copies L)

def IsLat.toLat (h : IsLat Y X) : Lat L := ⟦⟨(Y, X), h⟩⟧

open Classical in
def lat (Y X : L.Sheaf Unit) : Lat L := if h : IsLat Y X then h.toLat else IsLat.top.toLat

theorem lat_eq_iff (h : IsLat Y X) (k : IsLat Y' X') : lat Y X = lat Y' X' ↔ ∃ g, move g Y = Y' ∧ move g X = X' := by
  simp only [lat, h, k, dite_true]; exact Quotient.eq (r := copies L)

theorem lat_move (g) (Y X : L.Sheaf Unit) : lat (move g Y) (move g X) = lat Y X := by
  by_cases h : IsLat Y X
  · exact ((lat_eq_iff h (h.move g)).2 ⟨g, rfl, rfl⟩).symm
  · have : ¬IsLat (move g Y) (move g X) := fun k => h (by simpa using k.move g⁻¹)
    simp [lat, h, this]

theorem Lat.exists_off {α : Type} [Countable α] (x : Lat L) (F : α → L.Sheaf ι) :
    ∃ Y X, lat Y X = x ∧ IsLat Y X ∧ ∀ a, Sheaf.Apart Y (F a) ∧ Sheaf.Apart X (F a) := by
  obtain ⟨⟨Y, X⟩, h⟩ := x
  obtain ⟨S, c, l⟩ := exists_lies_family F
  obtain ⟨T, d, k⟩ := exists_lies (Y.prod X)
  obtain ⟨g, -, e⟩ := Lies.exists_move (F := (⊤ : L.Sheaf Unit)) (S := ∅) (by simp) c (by simp) d
  exact ⟨_, _, (lat_move g Y X).trans (dite_eq_left h), h.move g, fun a => by simpa [prod_apart] using (Lies.apart (l a) (Lies.image k g) e).symm⟩

theorem Lat.exists_rep (x : Lat L) (F : L.Sheaf ι) : ∃ Y X, lat Y X = x ∧ IsLat Y X ∧ Sheaf.Apart Y F ∧ Sheaf.Apart X F := by
  simpa using x.exists_off fun _ : Unit => F

theorem exists_lift {α : Sort*} (F : L.Sheaf ι) (f : L.Sheaf Unit → L.Sheaf Unit → α) (e : ∀ g Y X, move g F = F → f (move g Y) (move g X) = f Y X) :
    ∃ φ : Lat L → α, ∀ Y X, IsLat Y X → Sheaf.Apart Y F → Sheaf.Apart X F → φ (lat Y X) = f Y X := by
  choose Y X k l a using fun x : Lat L => x.exists_rep F
  refine ⟨fun x => f (Y x) (X x), fun Y' X' h b c => ?_⟩
  obtain ⟨g, p, q⟩ := (lat_eq_iff (l _) h).1 (k _)
  obtain ⟨g', r, s⟩ := exists_move_both (prod_apart.2 (a (lat Y' X'))) (g := g) (g' := 1) (by simp [prod_apart, p, q, b, c])
  have u := congrArg (comap .inl) r
  have v := congrArg (comap .inr) r
  simp only [Lax.map_prod, prod_fst, prod_snd, p, q] at u v
  exact (e g' _ _ (by simpa using s)).symm.trans (by rw [u, v])

theorem move_prod_eq {g} (h : move g (F.prod G) = F.prod G) : move g F = F ∧ move g G = G :=
  ⟨by simpa [prod_fst] using congrArg (comap .inl) h, by simpa [prod_snd] using congrArg (comap .inr) h⟩

theorem exists_lift₂ (f f' : L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit)
    (e : ∀ g a b c d, f (move g a) (move g b) (move g c) (move g d) = move g (f a b c d) ∧
      f' (move g a) (move g b) (move g c) (move g d) = move g (f' a b c d) := by simp) :
    ∃ φ : Lat L → Lat L → Lat L, ∀ {Y X Y' X'}, IsLat Y X → IsLat Y' X' → Sheaf.Apart Y Y' → Sheaf.Apart X Y' → Sheaf.Apart Y X' →
      Sheaf.Apart X X' → φ (lat Y X) (lat Y' X') = lat (f Y X Y' X') (f' Y X Y' X') := by
  choose φ h using fun Y X : L.Sheaf Unit => exists_lift (Y.prod X) (fun Y' X' => lat (f Y X Y' X') (f' Y X Y' X')) fun g Y' X' h => by
    conv_lhs => rw [← (move_prod_eq h).1, ← (move_prod_eq h).2]
    simp only [e, lat_move]
  choose Y X k l _ using fun x : Lat L => x.exists_rep (⊤ : L.Sheaf Unit)
  refine ⟨fun x => φ (Y x) (X x), fun {A B Y' X'} p q a b c d => ?_⟩
  obtain ⟨g, u, v⟩ := (lat_eq_iff p (l _)).1 (k _).symm
  dsimp only
  rw [← u, ← v, ← lat_move g Y', h _ _ _ _ (q.move g) (by simp [apart_prod, a.symm, b.symm]) (by simp [apart_prod, c.symm, d.symm])]
  simp only [e, lat_move]

instance : Zero (Lat L) := ⟨lat ⊤ ⊤⟩
instance : Add (Lat L) := ⟨(exists_lift₂ (fun Y _ Y' _ => Y * Y') fun _ X _ X' => X * X').choose⟩
instance : Min (Lat L) := ⟨(exists_lift₂ (fun Y X Y' X' => Y * X' ⊔ X * Y') fun _ X _ X' => X * X').choose⟩
instance : Max (Lat L) := ⟨(exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X _ X' => X * X').choose⟩
instance : Sub (Lat L) := ⟨(exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X Y' _ => X * Y').choose⟩

section
variable (h : IsLat Y X) (k : IsLat Y' X') (a : Sheaf.Apart Y Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart X Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
  (c : Sheaf.Apart Y X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (d : Sheaf.Apart X X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
include h k a b c d

theorem lat_add : lat Y X + lat Y' X' = lat (Y * Y') (X * X') :=
  (exists_lift₂ (fun Y _ Y' _ => Y * Y') fun _ X _ X' => X * X').choose_spec h k a b c d
theorem lat_inf : lat Y X ⊓ lat Y' X' = lat (Y * X' ⊔ X * Y') (X * X') :=
  (exists_lift₂ (fun Y X Y' X' => Y * X' ⊔ X * Y') fun _ X _ X' => X * X').choose_spec h k a b c d
theorem lat_sup : lat Y X ⊔ lat Y' X' = lat (Y * X' ⊓ X * Y') (X * X') :=
  (exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X _ X' => X * X').choose_spec h k a b c d
theorem lat_sub : lat Y X - lat Y' X' = lat (Y * X' ⊓ X * Y') (X * Y') :=
  (exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X Y' _ => X * Y').choose_spec h k a b c d

omit a
theorem IsLat.min : IsLat (Y * X' ⊔ X * Y') (X * X') := (h.mul k.hi).sup (h.hi.mul k)
theorem IsLat.max : IsLat (Y * X' ⊓ X * Y') (X * X') := (h.mul k.hi).inf (h.hi.mul k)
theorem IsLat.diff : IsLat (Y * X' ⊓ X * Y') (X * Y') := (h.mul k.hi).sub (h.hi.mul k)

end

def Lat.col : Lat L → ℝ := Quotient.lift (fun p => (height p.1.1 - height p.1.2) / rk (sat p.1.2)) fun _ _ ⟨_, a, b⟩ => by simp [← a, ← b]

theorem IsLat.col (h : IsLat Y X) : (lat Y X).col = (height Y - height X) / rk (sat X) := by simp only [lat, h, dite_true]; rfl

end GaussianFoundations.Places
end
end

-- Places/Lattice/CutFunction.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X Y U : L.Sheaf Unit} {F F' G G' H : L.Sheaf ι} (z w : Lat L)

theorem exists_cut (F G : L.Sheaf ι) : ∃ φ : Lat L → ℝ, ∀ Y X, IsLat Y X → Sheaf.Apart Y (F.prod G) → Sheaf.Apart X (F.prod G) →
    φ (lat Y X) = len (X • G) (X • F ⊔ Y • G) / rk (sat X) :=
  exists_lift _ _ fun g Y X h => by rw [← len_move g (X • G)]; simp [move_prod_eq h]

def cut (F G : L.Sheaf ι) : Lat L → ℝ := (exists_cut F G).choose

section
variable (h : IsLat Y X) (a : Sheaf.Apart Y F) (b : Sheaf.Apart Y G) (c : Sheaf.Apart X F) (d : Sheaf.Apart X G)
include h

include b d in
theorem IsLat.sat_smul : sat (Y • G) = sat (X • G) := by rw [Sheaf.sat_smul b, Sheaf.sat_smul d, h.sat_eq]

include a b c d

theorem IsLat.cut : cut F G (lat Y X) = len (X • G) (X • F ⊔ Y • G) / rk (sat X) :=
  (exists_cut F G).choose_spec Y X h (apart_prod.2 ⟨a, b⟩) (apart_prod.2 ⟨c, d⟩)

theorem IsLat.cut_of_le (l : F ≤ G) : Places.cut F G (lat Y X) = rk (sat G) * (lat Y X).col - len (X • F) (Y • G) / rk (sat X) := by
  rw [h.cut a b c d, len_of_ge (sup_le (smul_le_smul_right d l) (smul_le_smul_left d h.le)), h.col, len, height_smul b, height_smul d, h.sat_eq]; ring

end

theorem len_sup_congr (l : H ≤ G) (e : F ⊓ G = F' ⊓ G) : len G (F ⊔ H) = len G (F' ⊔ H) := by
  simp only [len_eq, inf_comm G, sup_comm _ H, sup_inf_assoc_of_le _ l, e]

@[simp] theorem cut_move (g) (F G : L.Sheaf ι) : cut (move g F) (move g G) z = cut F G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (F.prod G)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [h.cut (F := F), ← lat_move g, (h.move g).cut, ← len_move g (X • G)] <;> simp [*]

theorem cut_inf (F G : L.Sheaf ι) : cut (F ⊓ G) G z = cut F G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (F.prod G)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut, Sheaf.Apart.smul_inf]
  rw [len_sup_congr (F' := X • F) (Sheaf.smul_le_smul_left ‹_› h.le) (by simp)]

theorem cut_sup (F G : L.Sheaf ι) : cut F (F ⊔ G) z = cut F G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (F.prod G)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut, Sheaf.Apart.smul_sup, len]
  have : Y • F ≤ X • F := Sheaf.smul_le_smul_left ‹_› h.le
  congr 3 <;> order

theorem cut_map (f : Mat ι κ) (F : L.Sheaf κ) (G : L.Sheaf ι) : cut F (G.map f) z = cut (F.comap f) G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (((F.comap f).prod (G.map f)).prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut, smul_map, smul_comap]
  rw [len_sup_congr (F' := (X • F).comap f) (Sheaf.smul_le_smul_left ‹_› h.le) (by rw [inf_assoc, inf_eq_right.2 (smul_le_pow X G)])]
  have a := len_sup_eq ((X • G).map f) ((Y • G).map f) (X • F)
  rw [← Lin.Sub.map_sup, len_map, len_sup_eq, len_map f (Y • G)] at a
  rw [sup_comm, ← add_right_cancel a, sup_comm]

theorem cut_anti (l : F ≤ F') (G : L.Sheaf ι) : cut F' G z ≤ cut F G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (F'.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut]
  exact div_le_div_of_nonneg_right (len_anti_right (sup_le_sup_right (Sheaf.smul_le_smul_right ‹_› l) _)
    (inf_le_left.trans (by simp [h.sat_smul, *]))) h.pos.le

theorem cut_mono (F : L.Sheaf ι) (l : G ≤ G') : cut F G z ≤ cut F G' z := by
  wlog k : F ≤ G generalizing G G'
  · simpa only [cut_sup] using this (sup_le_sup_left l F) le_sup_left
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (G'.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have e {G : L.Sheaf ι} (l : F ≤ G) (a : Sheaf.Apart Y G) (b : Sheaf.Apart X G) : sat (X • F) ≤ sat (Y • G) :=
    h.sat_smul a b ▸ sat.mono (Sheaf.smul_le_smul_right b l)
  rw [h.cut_of_le ‹_› ‹_› ‹_› ‹_› k, h.cut_of_le ‹_› ‹_› ‹_› ‹_› (k.trans l)]
  gcongr
  exacts [h.col ▸ div_nonneg (sub_nonneg.2 (height_anti h.le h.sat_eq.ge)) h.pos.le, rk_mono (sat.mono l), h.pos.le,
    len_mono le_rfl (Sheaf.smul_le_smul_right ‹_› l) (e k ‹_› ‹_›)]

@[simp] theorem cut_self (F : L.Sheaf ι) : cut F F z = 0 := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z F
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp [h.cut, len_of_le, *]

theorem cut_nonneg (F G : L.Sheaf ι) : 0 ≤ cut F G z := by simpa [cut_sup] using cut_mono z F (le_sup_left (a := F) (b := G))

theorem cut_bot (G : L.Sheaf ι) : cut ⊥ G z = rk (sat G) * z.col := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z G
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp [h.cut_of_le, *]

theorem cut_triangle (F G H : L.Sheaf ι) : cut F H z ≤ cut F G z + cut G H z := by
  wlog k : F ≤ G ∧ G ≤ H generalizing G H
  · have := this (F ⊔ G) (F ⊔ G ⊔ H) (by simp)
    rw [cut_sup, cut_sup] at this
    linarith [cut_mono z F (le_sup_right : H ≤ F ⊔ G ⊔ H), cut_anti z (le_sup_right : G ≤ F ⊔ G) H]
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (H.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut, ← add_div]
  have a : X • F ≤ X • G := Sheaf.smul_le_smul_right ‹_› ‹_›
  have b : X • G ≤ X • H := Sheaf.smul_le_smul_right ‹_› ‹_›
  have c := len_sup_eq (X • H) (X • G) (X • F ⊔ Y • H)
  rw [← sup_assoc, sup_eq_left.2 a, sup_eq_left.2 b, add_comm] at c
  have d : len (X • G) (X • F ⊔ Y • H) ≤ len (X • G) (X • F ⊔ Y • G) :=
    len_mono le_rfl (sup_le_sup_left (Sheaf.smul_le_smul_right ‹_› ‹_›) _) (by simp [h.sat_smul, *])
  exact div_le_div_of_nonneg_right (by linarith) h.pos.le

theorem cut_smul (a : Sheaf.Apart U F) (b : Sheaf.Apart U G) : cut (U • F) (U • G) z = rk (sat U) * cut F G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (U.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut, smul_comm _ U, ← Sheaf.Apart.smul_sup]
  rw [len_smul_right (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by simp [h.sat_smul, *]), mul_div_assoc]

theorem IsLat.cut_add (h : IsLat Y X) (a : Sheaf.Apart Y F) (b : Sheaf.Apart Y G) (c : Sheaf.Apart X F) (d : Sheaf.Apart X G) (w : Lat L) :
    Places.cut F G (lat Y X + w) - Places.cut F G (lat Y X) = Places.cut (X • F) (Y • G) w / rk (sat X) := by
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep w ((Y.prod X).prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have m := h.mul k
  have e := len_smul_right (I := X') (F := X • G) (F' := X • F ⊔ Y • G) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by simp [h.sat_smul, *])
  have s := len_sup_eq (X' • X • G) (X' • Y • G) (X' • X • F ⊔ Y' • Y • G)
  have p : Y' • Y • G ≤ X' • Y • G := Sheaf.smul_le_smul_left (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) k.le
  rw [sup_eq_left.2 (Sheaf.smul_le_smul_right (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (Sheaf.smul_le_smul_left d h.le)), sup_left_comm, sup_eq_left.2 p,
    ← Sheaf.Apart.smul_sup (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), e] at s
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [lat_add h k, h.cut, k.cut, m.cut, rk_mul]
  simp only [mul_comm X, mul_comm Y, mul_smul, s]
  have := h.pos; have := k.pos; field_simp; ring

theorem cut_sat (l : F ≤ G) : cut F G z = (rk (sat G) - rk (sat F)) * z.col + cut F (G ⊓ sheaf (sat F)) z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z ((sheaf (sat F)).prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [h.cut_of_le ‹_› ‹_› ‹_› ‹_› l, h.cut_of_le ‹_› (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) ‹_› (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (le_inf l (le_sheaf_sat F)), smul_inf_sheaf ‹_› ‹_›, len_eq, len_eq,
    ← inf_assoc, inf_eq_left.2 (inf_le_left.trans ((smul_le_self X F).trans (le_sheaf_sat F)))]
  simp [sat.mono l]; ring

theorem prod_sup_prod {L : Lin} (F G : L.Sub ι) (F' G' : L.Sub κ) : F.prod F' ⊔ G.prod G' = (F ⊔ G).prod (F' ⊔ G') := by
  refine le_antisymm (sup_le (prod_mono le_sup_left le_sup_left) (prod_mono le_sup_right le_sup_right)) fun x h => ?_
  obtain ⟨⟨a, p, b, q, e⟩, a', p', b', q', e'⟩ := (mem_prod.1 h).imp mem_sup.1 mem_sup.1
  exact mem_sup.2 ⟨Sum.elim a a', mem_prod.2 ⟨p, p'⟩, Sum.elim b b', mem_prod.2 ⟨q, q'⟩, funext (Sum.rec (congrFun e) (congrFun e'))⟩

theorem cut_prod (F G : L.Sheaf ι) (F' G' : L.Sheaf κ) : cut (F.prod F') (G.prod G') z = cut F G z + cut F' G' z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z ((F.prod F').prod (G.prod G'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp [h.cut, apart_prod, smul_prod, prod_sup_prod, add_div, *]

theorem cut_map_le (f : Mat ι κ) (l : F ≤ G) : cut (F.map f) ⊤ z - cut (G.map f) ⊤ z ≤ cut F ⊤ z - cut G ⊤ z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (((F.map f).prod (G.map f)).prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have m : X • F ≤ X • G := Sheaf.smul_le_smul_right ‹_› l
  have a K : len (X • G) K - len (X • F) K = len (X • G) (X • F ⊔ K) := by rw [sub_eq_iff_eq_add, ← len_sup_eq, sup_eq_left.2 m]
  simp (disch := first | ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done) | exact le_top) only [h.cut_of_le, smul_map, len_map, a, sub_sub_sub_cancel_left, ← sub_div]
  refine div_le_div_of_nonneg_right (len_mono le_rfl (sup_le_sup_left ?_ _) ((sat.mono (smul_le_pow X G)).trans (by simp [h.sat_eq]))) h.pos.le
  exact (smul_comap (F := ⊤) f (by simp)).le.trans inf_le_left

theorem cut_add_cut_le (l : F ≤ G) (l' : G ≤ H) (s : sat H ≤ sat F) : cut F G z + cut G H w ≤ cut F H (w + z) := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (H.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep w ((Y.prod X).prod (H.prod (F.prod G)))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have e : sat F = sat H := (sat.mono (l.trans l')).antisymm s
  have e' : sat G = sat H := (sat.mono l').antisymm (s.trans (sat.mono l))
  have t := len_triangle (F := X' • X • F) (G := X' • Y • G) (H := Y' • Y • H) ?_ ?_
  rw [len_smul_right (I := X') (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), smul_comm X' Y, smul_comm Y' Y, len_smul_right (I := Y) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))] at t
  any_goals (simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [sat_smul, e, e', h.sat_eq, k.sat_eq, le_rfl]; done)
  have m := k.mul h
  have := l.trans l'
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [lat_add k h, h.cut_of_le, k.cut_of_le, m.cut_of_le, h.col, k.col, m.col, rk_mul, height_mul, mul_smul, smul_comm Y' Y,
    h.sat_eq, k.sat_eq, e'] at t ⊢
  have := h.pos; have := k.pos; field_simp; linarith

theorem cut_top_eq (h : IsLat Y X) (a : Sheaf.Apart Y F) (b : Sheaf.Apart X F) :
    len (X • F) (Y.pow ι) = rk (sat X) * (Nat.card ι * (lat Y X).col - cut F ⊤ (lat Y X)) := by
  have := h.pos; simp [h.cut_of_le, a, b]; field_simp

theorem IsLat.col_inf (h : IsLat Y X) (z : Lat L) : (lat Y X ⊓ z).col = Places.cut Y X z / rk (sat X) := by
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep z (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have m := h.min k
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [lat_inf h k, m.col, k.cut, ← Sheaf.mul_def, mul_comm X', mul_comm Y', len_of_ge m.le, rk_mul]; ring

theorem IsLat.col_sub {X' Y' : L.Sheaf Unit} (h : IsLat Y X) (k : IsLat Y' X') (a : Sheaf.Apart Y Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart X Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
    (c : Sheaf.Apart Y X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (d : Sheaf.Apart X X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) :
    (lat Y X - lat Y' X').col = len (X * Y') (Y * X') / (rk (sat X) * rk (sat X')) := by
  rw [lat_sub h k, (h.diff k).col, len_eq, inf_comm, rk_mul b, k.sat_eq]

end GaussianFoundations.Places
end
end

-- Places/Lattice/Packing.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Ψ : L.Sheaf (ι ⊕ κ)} {Φ : L.Sheaf (ι ⊕ Unit)}
  {Q I : L.Sheaf Unit} {F G : L.Sheaf ι}

theorem rk_sat_map_eq {f : Mat ι κ} (h : ∀ x ∈ F, f.app x = 0 → x = 0) : rk (sat (F.map f)) = rk (sat F) := by
  have e : sat F ⊓ ker f = ⊥ := by simpa using congrArg (sat ·) (le_bot_iff.1 fun x k => h x k.1 k.2 : F ⊓ ker f = ⊥)
  simpa [e] using rk_exact f (sat F)

theorem apart_pack {H : L.Sheaf μ} (h : Sheaf.Apart H Ψ) (k : Sheaf.Apart H F) : Sheaf.Apart H (pack Ψ F) := .symm ((ApartFrom H).pack h.symm k.symm)

structure IsConstantBasePacking (Ψ : L.Sheaf (ι ⊕ κ)) (Q : L.Sheaf Unit) : Prop extends Packs Ψ Q where
  height_eq : height Q = 0
  apart {μ : Type} [Finite μ] {F : L.Sheaf μ} : Sheaf.Apart F Ψ → Sheaf.Apart Q F

namespace IsConstantBasePacking
variable (h : IsConstantBasePacking Ψ Q)
include h

theorem smul_eq (a : Sheaf.Apart Q F) : Q • F = F ⊓ Q.pow ι := by
  rw [← sheaf_sat_of_height h.height_eq.le] at a ⊢; exact sheaf_smul a

theorem graph (a : Sheaf.Apart F Ψ) : (Ψ ⊓ F.comap .fst).map .fst = Q • F := by rw [map_inf_comap, h.map_fst, h.smul_eq (h.apart a), inf_comm]

theorem eq_map (a : Sheaf.Apart F Ψ) {K : L.Sheaf μ} {f : Mat μ ι} {g : Mat μ κ} (m : ∀ z ∈ K, Sum.elim (f.app z) (g.app z) ∈ Ψ)
    (e : K.map f = Q • F) : pack Ψ F = K.map g := by
  rw [← h.pack_inf_base, ← h.smul_eq (h.apart a), ← e]
  exact h.pack_eq fun x y k => exists_congr fun z => and_congr_right fun hz => h.eq_iff (m z hz) k

theorem eq_snd (a : Sheaf.Apart F Ψ) {K} (l : K ≤ Ψ) (e : K.map .fst = Q • F) : pack Ψ F = K.map .snd :=
  h.eq_map a (fun z k => by convert l k; ext (_ | _) <;> simp) e

theorem height_rk (a : Sheaf.Apart F Ψ) : height (pack Ψ F) = rk (sat Q) * height F ∧ rk (sat (pack Ψ F)) = rk (sat Q) * rk (sat F) := by
  have z x (k : x ∈ Ψ) : Mat.fst.app x = 0 ↔ Mat.snd.app x = 0 := h.zero_iff (by convert k; ext (_ | _) <;> simp)
  have i x (k : x ∈ Ψ ⊓ F.comap .fst) (e : Mat.fst.app x = 0) : x = 0 := by simpa [funext_iff] using And.intro e ((z x k.1).1 e)
  have j x (k : x ∈ Ψ ⊓ F.comap .fst) e := i x k ((z x k.1).2 e)
  rw [pack, height_map_eq j, ← height_map_eq i, rk_sat_map_eq j, ← rk_sat_map_eq i, h.graph a, height_smul (h.apart a), rk_smul (h.apart a), h.height_eq]
  simp

theorem sup (a : Sheaf.Apart F Ψ) (b : Sheaf.Apart G Ψ) : pack Ψ (F ⊔ G) = pack Ψ F ⊔ pack Ψ G :=
  (h.eq_snd (a.sup_left b) (K := Ψ ⊓ F.comap .fst ⊔ Ψ ⊓ G.comap .fst) (by simp)
    (by rw [Lin.Sub.map_sup, h.graph a, h.graph b, (h.apart a).smul_sup (h.apart b)])).trans (Lin.Sub.map_sup ..)

theorem smul (a : Sheaf.Apart F Ψ) (b : Sheaf.Apart I Ψ) (c : Sheaf.Apart I F) : pack Ψ (I • F) = I • pack Ψ F :=
  have d := b.inf_right (apart_comap .fst c)
  (h.eq_snd (b.smul_left a) (K := I • (Ψ ⊓ F.comap .fst)) ((smul_le_self ..).trans inf_le_left)
    (by rw [← smul_map _ d, h.graph a, smul_comm])).trans (smul_map _ d).symm

theorem cut (a : Sheaf.Apart F Ψ) (b : Sheaf.Apart G Ψ) (z : Lat L) : cut (pack Ψ F) (pack Ψ G) z = rk (sat Q) * cut F G z := by
  obtain ⟨Y, X, latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep z (((pack Ψ F).prod (pack Ψ G)).prod (Ψ.prod (F.prod G)))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [k.cut, len, ← h.smul, ← h.sup, h.height_rk]; ring

end IsConstantBasePacking

theorem exists_packer (ι κ : Type) [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ] (H : L.Sheaf μ) : ∃ (Φ : L.Sheaf (ι ⊕ Unit)) (Q : L.Sheaf Unit),
    IsConstantBasePacking Φ Q ∧ IsConstantBasePacking (packAlong κ Φ) Q ∧ rk (sat Q) = (Nat.card ι : ℝ)⁻¹ ∧ Sheaf.Apart H Φ := by
  obtain ⟨S, c, l⟩ := exists_lies H
  obtain ⟨Φ, p, b, z, o⟩ := exists_fresh_packing L ι c
  have n : Neutral Φ := ⟨b, z⟩
  have q : IsPacking (sheaf Φ) := ⟨⟨sheaf (packBase Φ), by rw [← sheaf_map _ n, p.packs.map_fst, sheaf_pow (Bdl.packBase b)]⟩,
    by rw [← sheaf_map _ n, p.target, sheaf_top], by rw [← sheaf_ker, ← sheaf_inf b (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), p.functional, sheaf_bot],
    by rw [← sheaf_ker, ← sheaf_inf b (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), p.injective, sheaf_bot]⟩
  have z : height (packBase (sheaf Φ)) = 0 := le_antisymm ((height_comap_le ..).trans ((height_map_le ..).trans (height_neutral n).le)) (by simp)
  refine ⟨_, _, ⟨q.packs, z, fun a => (ApartFrom _).packBase a.symm⟩, ⟨q.along κ, z, fun a => ?_⟩, by simpa [b] using p.rk_base,
    Lies.apart_compl l (lies_sheaf o)⟩
  convert Sheaf.Apart.of_mem ((ApartFrom _).packBase a.symm.mem) using 1
  rw [packBase.eq_1 (packAlong ..), (q.along κ).map_fst]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem apart_along {H : L.Sheaf μ} (h : Sheaf.Apart H Φ) : Sheaf.Apart H (packAlong κ Φ) := .symm ((ApartFrom H).packAlong h.symm)

theorem IsConstantBasePacking.product (h : IsConstantBasePacking Φ Q) (k : IsConstantBasePacking (packAlong κ Φ) Q) {G : L.Sheaf κ} (a : Sheaf.Apart F Φ) (b : Sheaf.Apart G Φ)
    (c : Sheaf.Apart G F) : pack (packAlong κ Φ) (Sheaves.product G F) = pack Φ F • G := by
  have d := b.inf_right (apart_comap .fst c)
  conv_rhs => rw [smul_eq_reindex, pack, product_map _ d, reindex_eq_map, map_map]
  refine k.eq_map (apart_along (b.product_left a)) (f := Mat.fst.right κ) (fun z m => mem_packAlong.2 fun i => ?_)
    (by rw [← product_map _ d, h.graph a, product_smul])
  convert (mem_inf.1 (mem_right.1 (product_le_right _ _ m) i)).1 with (_ | _) <;> simp

theorem exists_lat (l : F ≤ G) (s : sat G ≤ sat F) :
    ∃ x : Lat L, height F - height G = rk (sat G) * x.col ∧ ∀ z, cut F G z = rk (sat G) * (x ⊓ z).col := by
  obtain rfl | n := eq_or_ne G ⊥
  · obtain rfl := le_bot_iff.1 l; exact ⟨0, by simp⟩
  have p : 0 < rk (sat G) := (rk_nonneg _).lt_of_ne' (by simpa)
  have q := p.trans_le (rk_le_card _)
  have : Nonempty ι := (Nat.card_pos_iff.1 (mod_cast q)).1
  obtain ⟨Φ, Q, h, -, r, a⟩ := exists_packer ι Unit (F.prod G)
  obtain ⟨a, b⟩ := prod_apart.1 a
  have k : IsLat (pack Φ F) (pack Φ G) := ⟨pack_mono l, by simp [(sat.mono l).antisymm s], by rw [(h.height_rk b).2, r]; positivity⟩
  refine ⟨lat (pack Φ F) (pack Φ G), ?_, fun z => ?_⟩ <;> simp only [k.col, k.col_inf, h.height_rk a, h.height_rk b, h.cut a b, r] <;> field_simp

end GaussianFoundations.Places
end
end

-- Ideles/FiniteCompletions.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function WithZeroMulInt

variable {K : Type} [Field K] [NumberField K] (v : Place K)

theorem one_lt_pnorm' : (1 : ℝ) < pnorm v := mod_cast one_lt_pnorm v
theorem pnorm_pos : (0 : ℝ) < pnorm v := one_pos.trans (one_lt_pnorm' v)

instance instCharZeroAdicCompletionRingOfIntegers : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective

variable {v}

theorem norm_eq_zpow {y : v.adicCompletion K} {n : ℤ} (h : Valued.v y = WithZero.exp n) : ‖y‖ = (pnorm v : ℝ) ^ n := by
  rw [FinitePlace.norm_def, h, toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change (((pnorm v : NNReal) ^ n : NNReal) : ℝ) = _
  simp

theorem exists_norm_eq_zpow {y : v.adicCompletion K} (h : y ≠ 0) : ∃ n : ℤ, ‖y‖ = (pnorm v : ℝ) ^ n :=
  ⟨_, norm_eq_zpow (WithZero.exp_log (by simpa)).symm⟩

theorem norm_le_zpow_iff {y : v.adicCompletion K} {n : ℤ} : ‖y‖ ≤ (pnorm v : ℝ) ^ n ↔ Valued.v y ≤ WithZero.exp n := by
  rcases eq_or_ne y 0 with rfl | h
  · simpa using (zpow_pos (pnorm_pos v) n).le
  obtain ⟨m, e⟩ : ∃ m : ℤ, Valued.v y = WithZero.exp m := ⟨_, (WithZero.exp_log (by simpa)).symm⟩
  rw [norm_eq_zpow e, e, zpow_le_zpow_iff_right₀ (one_lt_pnorm' v), WithZero.exp_le_exp]

theorem norm_lt_one_iff {y : v.adicCompletion K} : ‖y‖ < 1 ↔ ‖y‖ ≤ (pnorm v : ℝ)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  obtain ⟨n, e⟩ := exists_norm_eq_zpow h
  rw [e, ← zpow_neg_one, zpow_le_zpow_iff_right₀ (one_lt_pnorm' v), zpow_lt_one_iff_right₀ (one_lt_pnorm' v)]
  omega

theorem norm_sub_le_max (a b : v.adicCompletion K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_sub_lt {a b c : v.adicCompletion K} {ε : ℝ} (p : ‖a - b‖ < ε) (q : ‖c - b‖ < ε) : ‖a - c‖ < ε := by
  simpa using (norm_sub_le_max _ _).trans_lt (max_lt p q)

variable (v)

theorem valued_algebraMap (a : K) : Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a :=
  v.valuedAdicCompletion_eq_valuation' a

theorem norm_le_pow_iff (a : 𝓞 K) (n : ℕ) : ‖algebraMap K (v.adicCompletion K) a‖ ≤ (pnorm v : ℝ)⁻¹ ^ n ↔ a ∈ v.asIdeal ^ n := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, norm_le_zpow_iff, valued_algebraMap, ← v.intValuation_le_pow_iff_mem,
    ← v.valuation_of_algebraMap (K := K)]

theorem norm_int_le (a : 𝓞 K) : ‖algebraMap K (v.adicCompletion K) a‖ ≤ 1 := by simpa using norm_le_pow_iff v a 0

theorem norm_int_lt_iff (a : 𝓞 K) : ‖algebraMap K (v.adicCompletion K) a‖ < 1 ↔ a ∈ v.asIdeal := by
  rw [norm_lt_one_iff]; simpa using norm_le_pow_iff v a 1

theorem norm_nat_le (N : ℕ) : ‖(N : v.adicCompletion K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ N

theorem norm_nat_le_of_dvd {N M : ℕ} (h : N ∣ M) : ‖(M : v.adicCompletion K)‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le v k)

theorem exists_pow_lt {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, (pnorm v : ℝ)⁻¹ ^ n < ε :=
  exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))

theorem exists_int_eq {a : K} (h : ∀ v : Place K, ‖algebraMap K (v.adicCompletion K) a‖ ≤ 1) : ∃ b : 𝓞 K, (b : K) = a :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K a fun v => valued_algebraMap v a ▸ Valued.toNormedField.norm_le_one_iff.1 (h v)

theorem isIntegral_iff {a : K} : IsIntegral ℤ a ↔ ∀ v : Place K, ‖algebraMap K (v.adicCompletion K) a‖ ≤ 1 :=
  ⟨fun h v => norm_int_le v ⟨a, h⟩, fun h => by obtain ⟨b, rfl⟩ := exists_int_eq h; exact b.2⟩

theorem eventually_norm_eq_one {a : K} (h : a ≠ 0) : ∀ᶠ v : Place K in cofinite, ‖algebraMap K (v.adicCompletion K) a‖ = 1 :=
  eventually_unit (diag (.mk0 a h))

variable (K) in
theorem eventually_norm_nat {N : ℕ} (h : N ≠ 0) : ∀ᶠ v : Place K in cofinite, ‖(N : v.adicCompletion K)‖ = 1 := by
  simpa only [map_natCast] using eventually_norm_eq_one (a := (N : K)) (mod_cast h)

theorem exists_nat_small (S : Finset (Place K)) {ε : Place K → ℝ} (h : ∀ v, 0 < ε v) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, ‖(N : v.adicCompletion K)‖ < ε v := by
  choose n hn using fun v => exists_pow_lt v (h v)
  refine ⟨∏ v ∈ S, pnorm v ^ n v, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (one_lt_pnorm v).ne_bot, fun v m =>
    ((norm_nat_le_of_dvd v (Finset.dvd_prod_of_mem _ m)).trans ?_).trans_lt (hn v)⟩
  simpa using (norm_le_pow_iff v _ _).2 (Ideal.pow_mem_pow v.asIdeal.absNorm_mem (n v))

theorem exists_int_near {y : v.adicCompletion K} (h : ‖y‖ ≤ 1) {ε : ℝ} (pos : 0 < ε) : ∃ a : 𝓞 K, ‖y - algebraMap K _ a‖ < ε := by
  obtain ⟨b, hb⟩ := (v.denseRange_algebraMap K).exists_dist_lt y (lt_min pos one_pos)
  rw [dist_eq_norm, lt_min_iff] at hb
  obtain ⟨n, hn⟩ := exists_pow_lt v pos
  have := (norm_sub_le_max _ _).trans (max_le h hb.2.le)
  rw [sub_sub_cancel, Valued.toNormedField.norm_le_one_iff, valued_algebraMap] at this
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer this (.mk0 (WithZero.exp (-n : ℤ)) WithZero.exp_ne_zero)
  refine ⟨a, norm_sub_lt hb.1 (lt_of_le_of_lt ?_ hn)⟩
  rw [← map_sub, inv_pow, ← zpow_natCast, ← zpow_neg, norm_le_zpow_iff, valued_algebraMap]
  exact ha.le

theorem exists_int_congr {y : ∀ v : Place K, v.adicCompletion K} (h : ∀ v, ‖y v‖ ≤ 1) {N : ℕ} (ne : N ≠ 0) :
    ∃ a : 𝓞 K, ∀ v, ‖y v - algebraMap K _ a‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  have pos (v : Place K) : 0 < ‖(N : v.adicCompletion K)‖ := norm_pos_iff.2 (mod_cast ne)
  choose b hb using fun v => exists_int_near v (h v) (pos v)
  choose n hn using fun v => exists_pow_lt v (pos v)
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := (eventually_cofinite.1 (eventually_norm_nat K ne)).toFinset)
    (·.asIdeal) n (fun v _ => v.prime) (fun _ _ _ _ k e => k (HeightOneSpectrum.ext e)) (b ·)
  refine ⟨a, fun v => ?_⟩
  by_cases e : ‖(N : v.adicCompletion K)‖ = 1
  · exact e ▸ (norm_sub_le_max _ _).trans (max_le (h v) (norm_int_le v a))
  · refine (norm_sub_lt (hb v) (lt_of_le_of_lt ?_ (hn v))).le
    simpa using (norm_le_pow_iff v _ _).2 (ha v ((Set.Finite.mem_toFinset _).2 e))

variable (K) in
theorem exists_residues {N : ℕ} (ne : N ≠ 0) : ∃ T : Finset (𝓞 K), ∀ a : 𝓞 K, ∃ b ∈ T, ∀ v : Place K,
    ‖algebraMap K (v.adicCompletion K) b - algebraMap K _ a‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  have := Ring.HasFiniteQuotients.finiteQuotient (I := Ideal.span {(N : 𝓞 K)}) (by simpa)
  refine ⟨(Set.finite_range fun q : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)} => q.out).toFinset, fun a =>
    ⟨(Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) a).out, by simp, fun v => ?_⟩⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) a)))
  rw [eq_add_of_sub_eq e]
  simpa using mul_le_of_le_one_right (norm_nonneg (N : v.adicCompletion K)) (norm_int_le v c)

instance instCompactSpaceSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : CompactSpace (v.adicCompletionIntegers K) := by
  refine isCompact_iff_compactSpace.1 (TotallyBounded.isCompact_of_isClosed (s := (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (Metric.totallyBounded_iff.2 fun ε pos => ?_) (Valued.isClosed_valuationSubring _))
  obtain ⟨N, ne, h⟩ := exists_nat_small {v} fun _ => pos
  obtain ⟨T, hT⟩ := exists_residues K ne
  refine ⟨(fun a : 𝓞 K => algebraMap K _ a) '' T, T.finite_toSet.image _, fun y m => ?_⟩
  obtain ⟨a, ha⟩ := exists_int_near v (mem_integers.1 m) pos
  obtain ⟨b, m, hb⟩ := hT a
  exact Set.mem_biUnion ⟨b, m, rfl⟩ (mem_ball_iff_norm.2 (norm_sub_lt ha ((hb v).trans_lt (h v (by simp)))))

theorem norm_ev_pos (x : Idele K) : 0 < ‖ev v x.1‖ := (fin v x).norm_pos
@[simp] theorem ev_inv (x : Idele K) : ev v x⁻¹.1 = (ev v x.1)⁻¹ := map_units_inv ..
@[simp] theorem ev_zpow (x : Idele K) (n : ℤ) : ev v (x ^ n).1 = ev v x.1 ^ n := by simp [← fin_eq_ev]
@[simp] theorem diag_val (a : Kˣ) : (diag a).1 = algebraMap K (Adele K) a := rfl

def ord (x : Idele K) : ℤ := -(exists_norm_eq_zpow (fin v x).ne_zero).choose

theorem norm_ev (x : Idele K) : ‖ev v x.1‖ = (pnorm v : ℝ) ^ (-ord v x) := by
  rw [ord, neg_neg]; exact (exists_norm_eq_zpow (fin v x).ne_zero).choose_spec

theorem ord_eq_iff {x : Idele K} {n : ℤ} : ord v x = n ↔ ‖ev v x.1‖ = (pnorm v : ℝ) ^ (-n) := by
  rw [norm_ev, zpow_right_inj₀ (pnorm_pos v) (one_lt_pnorm' v).ne', neg_inj]

theorem Idele.induction {P : Idele K → Prop} (unit : ∀ x : Idele K, (∀ v, ‖ev v x.1‖ = 1) → P x)
    (step : ∀ x v (n : ℤ), P x → P (x * primeIdele v ^ n)) (x : Idele K) : P x := by
  classical
  obtain ⟨S, h⟩ : ∃ S : Finset (Place K), ∀ v ∉ S, ‖ev v x.1‖ = 1 :=
    ⟨(eventually_cofinite.1 (eventually_unit x)).toFinset, by simp [fin_eq_ev]⟩
  induction S using Finset.induction generalizing x with
  | empty => exact unit x (by simpa using h)
  | insert v S _ ih =>
    rw [← inv_mul_cancel_right x (primeIdele v ^ ord v x)]
    refine step _ _ _ (ih _ fun v' n => ?_)
    rw [Units.val_mul, map_mul, ev_inv, ev_zpow]
    rcases eq_or_ne v' v with rfl | k
    · rw [norm_mul, norm_inv, norm_zpow, norm_ev_primeIdele, inv_zpow', ← norm_ev, mul_inv_cancel₀ (norm_ev_pos ..).ne']
    · simpa [ev_primeIdele_ne k] using h v' (by simp [k, n])

end GaussianFoundations.Ideles
end
end

-- Ideles/Adeles.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding Set Module
open scoped Classical Pointwise

variable (K : Type) [Field K] [NumberField K]

def integral : Subring (Adele K) :=
  { carrier := {z | ∀ v, ‖ev v z‖ ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by simp, add_mem' p q v := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (p v) (q v))
    mul_mem' p q v := by rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (p v)).trans (q v) }

def multiples (N : ℕ) : AddSubgroup (Adele K) :=
  { carrier := {z | ∀ v, ‖ev v z‖ ≤ ‖(N : v.adicCompletion K)‖}
    zero_mem' := by simp
    neg_mem' := by simp, add_mem' p q v := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (p v) (q v)) }

def cube (r : ℝ) : Set (Adele K) := {z | ‖arch z‖ ≤ r ∧ z ∈ integral K}

def small (N : ℕ) (r : ℝ) : Set (Adele K) := {z | ‖arch z‖ ≤ r ∧ z ∈ multiples K N}

def domain : Set (Adele K) := {z | arch z ∈ ZSpan.fundamentalDomain (latticeBasis K) ∧ z ∈ integral K}

variable {K} {z : Adele K} {N M : ℕ} {r s : ℝ}

theorem mem_integral : z ∈ integral K ↔ ∀ v, ‖ev v z‖ ≤ 1 := Iff.rfl
theorem mem_multiples : z ∈ multiples K N ↔ ∀ v, ‖ev v z‖ ≤ ‖(N : v.adicCompletion K)‖ := Iff.rfl
@[simp] theorem mem_multiples_one : z ∈ multiples K 1 ↔ z ∈ integral K := by simp [mem_integral, mem_multiples]
@[simp] theorem small_one : small K 1 r = cube K r := by simp [small, cube]
theorem multiples_le (h : N ∣ M) : multiples K M ≤ multiples K N := fun _ m v => (m v).trans (norm_nat_le_of_dvd v h)
theorem integral_of_multiple (h : z ∈ multiples K N) : z ∈ integral K := fun v => (h v).trans (norm_nat_le v N)
theorem small_mono (h : N ∣ M) (l : r ≤ s) : small K M r ⊆ small K N s := fun _ m => ⟨m.1.trans l, multiples_le h m.2⟩
theorem small_subset_cube : small K N r ⊆ cube K r := fun _ m => ⟨m.1, integral_of_multiple m.2⟩
theorem cube_mono (l : r ≤ s) : cube K r ⊆ cube K s := fun _ m => ⟨m.1.trans l, m.2⟩

theorem add_mem_small {z' : Adele K} (p : z ∈ small K N r) (q : z' ∈ small K N s) : z + z' ∈ small K N (r + s) :=
  ⟨by rw [map_add]; exact norm_add_le_of_le p.1 q.1, add_mem p.2 q.2⟩

@[simp] theorem neg_mem_small : -z ∈ small K N r ↔ z ∈ small K N r := by simp [small]

theorem sub_mem_small {z' : Adele K} (p : z ∈ small K N r) (q : z' ∈ small K N s) : z - z' ∈ small K N (r + s) := by
  rw [sub_eq_add_neg]; exact add_mem_small p (neg_mem_small.2 q)

theorem sub_mem_cube {z' : Adele K} (p : z ∈ cube K r) (q : z' ∈ cube K s) : z - z' ∈ cube K (r + s) := by
  rw [← small_one] at *; exact sub_mem_small p q

theorem mul_mem_small {z' : Adele K} (p : z ∈ small K N r) (q : z' ∈ cube K s) : z * z' ∈ small K N (r * s) :=
  ⟨by rw [map_mul]; exact norm_mul_le_of_le p.1 q.1, fun v => by simpa using norm_mul_le_of_le (p.2 v) (q.2 v)⟩

theorem isOpen_integral : IsOpen (integral K : Set (Adele K)) := by
  have : IsOpen {z : Adele K | ∀ v : Place K, ev v z ∈ v.adicCompletionIntegers K} :=
    (RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _).preimage continuous_snd
  simpa only [mem_integers] using! this

theorem isOpen_multiples (h : N ≠ 0) : IsOpen (multiples K N : Set (Adele K)) := by
  convert isOpen_integral.preimage (continuous_const_mul (algebraMap K (Adele K) (N : K)⁻¹))
  ext z
  refine forall_congr' fun v => ?_
  rw [map_mul, ev_algebraMap, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast h))]

theorem isClosed_multiples : IsClosed (multiples K N : Set (Adele K)) := by
  change IsClosed {z | ∀ v, ‖ev v z‖ ≤ ‖(N : v.adicCompletion K)‖}
  rw [ofPred_forall]; exact isClosed_iInter fun v => isClosed_le (by (have fRule := @continuous_ev; fun_prop)) continuous_const

theorem isClosed_integral : IsClosed (integral K : Set (Adele K)) := (integral K).toAddSubgroup.isClosed_of_isOpen isOpen_integral

theorem isCompact_cylinder {C : Set (mixedSpace K)} (h : IsCompact C) : IsCompact {z | arch z ∈ C ∧ z ∈ integral K} := by
  let f (y : ∀ v : Place K, v.adicCompletionIntegers K) : Adele K := (0, ⟨fun v => y v, .of_forall fun v => (y v).2⟩)
  have c : Continuous f := continuous_const.prodMk (RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)
    (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))).continuous
  exact ((h.prod (isCompact_range c)).image (continuous_withArch continuous_fst continuous_snd)).of_isClosed_subset
    ((h.isClosed.preimage continuous_arch).inter isClosed_integral) fun z m =>
    ⟨(arch z, f fun v => ⟨ev v z, mem_integers.2 (m.2 v)⟩), ⟨m.1, mem_range_self _⟩, Adele.ext (arch_withArch ..) fun _ => rfl⟩

theorem isCompact_cube : IsCompact (cube K r) := by simpa [cube] using isCompact_cylinder (isCompact_closedBall (0 : mixedSpace K) r)

theorem isCompact_small : IsCompact (small K N r) :=
  isCompact_cube.of_isClosed_subset ((isClosed_le continuous_arch.norm continuous_const).inter isClosed_multiples) small_subset_cube

theorem small_mem_nhds (h : N ≠ 0) (p : 0 < r) : small K N r ∈ 𝓝 0 :=
  ((continuous_arch.norm.tendsto' 0 0 (by simp)).eventually_le_const p).and ((isOpen_multiples h).mem_nhds (zero_mem _))

theorem cube_mem_nhds (p : 0 < r) : cube K r ∈ 𝓝 0 := by simpa using small_mem_nhds (K := K) one_ne_zero p

theorem exists_small_subset {V : Set (Adele K)} (h : V ∈ 𝓝 0) : ∃ N : ℕ, N ≠ 0 ∧ small K N (N : ℝ)⁻¹ ⊆ V := by
  have sub {N M : ℕ+} (h : N ∣ M) : small K M (M : ℝ)⁻¹ ⊆ small K N (N : ℝ)⁻¹ :=
    small_mono (PNat.dvd_iff.1 h) (inv_anti₀ (mod_cast N.pos) (mod_cast PNat.le_of_dvd h))
  obtain ⟨N, k⟩ := exists_subset_nhds_of_isCompact (V := fun N : ℕ+ => small K N (N : ℝ)⁻¹) (U := V)
    (fun N M => ⟨N * M, sub (dvd_mul_right ..), sub (dvd_mul_left ..)⟩) (fun _ => isCompact_small) <| mem_nhdsSet_iff_forall.2 fun z m => by
      rw [mem_iInter] at m
      convert h
      refine Adele.ext ?_ fun v => ?_ <;> rw [map_zero] <;> by_contra n
      · obtain ⟨N, p, l⟩ := Real.exists_nat_pos_inv_lt (norm_pos_iff.2 n)
        exact l.not_ge (m ⟨N, p⟩).1
      · obtain ⟨N, p, l⟩ := exists_nat_small {v} fun _ => norm_pos_iff.2 n
        exact (l v (by simp)).not_ge ((m ⟨N, p.bot_lt⟩).2 v)
  exact ⟨N, N.ne_zero, k⟩

theorem hasBasis_small : (𝓝 (0 : Adele K)).HasBasis (· ≠ 0) fun N : ℕ => small K N (N : ℝ)⁻¹ :=
  ⟨fun _ => ⟨exists_small_subset, fun ⟨N, n, h⟩ => mem_of_superset (small_mem_nhds n (by positivity)) h⟩⟩

instance : LocallyCompactSpace (Adele K) := isCompact_cube.locallyCompactSpace_of_mem_nhds_of_addGroup (cube_mem_nhds one_pos)

theorem exists_nat_mul_integral (z : Adele K) : ∃ N : ℕ, N ≠ 0 ∧ N * z ∈ integral K := by
  obtain ⟨N, n, h⟩ := exists_nat_small (eventually_cofinite.1 (eventually_norm_le z)).toFinset
    (ε := fun v => 1 / (‖ev v z‖ + 1)) fun _ => by positivity
  refine ⟨N, n, fun v => ?_⟩
  rw [map_mul, map_natCast, norm_mul]
  by_cases l : ‖ev v z‖ ≤ 1
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le v N)).trans l
  · linarith [(lt_div_iff₀ (by positivity)).1 (h v ((Finite.mem_toFinset _).2 l)), norm_nonneg (N : v.adicCompletion K)]

theorem exists_add_integral (z : Adele K) : ∃ a : K, z + algebraMap K _ a ∈ integral K := by
  obtain ⟨N, n, h⟩ := exists_nat_mul_integral z
  obtain ⟨a, k⟩ := exists_int_congr h n
  refine ⟨-a / N, fun v => ?_⟩
  have : (N : v.adicCompletion K) ≠ 0 := mod_cast n
  rw [← mul_le_iff_le_one_right (norm_pos_iff.2 this), ← norm_mul]
  simpa [mul_add, mul_div_cancel₀ _ this, sub_eq_add_neg] using k v

theorem algebraMap_mem_integral (a : 𝓞 K) : algebraMap K _ a ∈ integral K := (norm_int_le · a)

theorem existsUnique_add_mem_domain (z : Adele K) : ∃! a : K, z + algebraMap K _ a ∈ domain K := by
  obtain ⟨a, h⟩ := exists_add_integral z
  obtain ⟨⟨y, m⟩, p, u⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (latticeBasis K) (arch (z + algebraMap K _ a))
  obtain ⟨b, rfl⟩ := (mem_span_latticeBasis K).1 m
  have e (b : K) : arch (z + algebraMap K _ (a + b)) = mixedEmbedding K b + arch (z + algebraMap K _ a) := by
    simp only [map_add, arch_algebraMap]; ring
  refine ⟨a + b, ⟨e b ▸ p, by rw [map_add, ← add_assoc]; exact add_mem h (algebraMap_mem_integral b)⟩, fun c k => ?_⟩
  obtain ⟨d, hd⟩ := exists_int_eq (a := c - a) (show algebraMap K _ (c - a) ∈ integral K by simpa using sub_mem k.2 h)
  obtain rfl : c = a + d := by rw [hd]; ring
  exact congrArg _ (mixedEmbedding_injective K (congrArg Subtype.val
    (u ⟨mixedEmbedding K d, (mem_span_latticeBasis K).2 ⟨d, rfl⟩⟩ (by have := k.1; rwa [e] at this))))

variable (K) in
theorem exists_domain_subset : ∃ r > 0, domain K ⊆ cube K r := by
  obtain ⟨r, p, h⟩ := (ZSpan.fundamentalDomain_isBounded (latticeBasis K)).exists_pos_norm_le
  exact ⟨r, p, fun z m => ⟨h _ m.1, m.2⟩⟩

instance : CompactSpace (Adele K ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  obtain ⟨r, -, h⟩ := exists_domain_subset K
  refine ⟨((isCompact_cube (r := r)).image QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ ?_⟩
  rintro ⟨z⟩ -
  obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
  exact ⟨_, h m, QuotientAddGroup.mk_add_of_mem _ ⟨a, rfl⟩⟩

variable (K) in
theorem countable : Countable K := (finBasis ℚ K).equivFun.injective.countable

instance : SigmaCompactSpace (Adele K) := by
  obtain ⟨r, -, h⟩ := exists_domain_subset K
  have := countable K
  refine .of_countable (range fun a : K => (· + algebraMap K _ a) ⁻¹' cube K r) (countable_range _)
    (forall_mem_range.2 fun a => (Homeomorph.addRight _).isCompact_preimage.2 isCompact_cube) (eq_univ_of_forall fun z => ?_)
  obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
  exact ⟨_, ⟨a, rfl⟩, h m⟩

instance : SecondCountableTopology (Adele K) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele K)
  have := (hasBasis_small (K := K)).isCountablyGenerated
  have : (uniformity (Adele K)).IsCountablyGenerated := comap.isCountablyGenerated (𝓝 (0 : Adele K)) _
  infer_instance

theorem mixedNorm_le {y : mixedSpace K} (h : ‖y‖ ≤ r) : mixedEmbedding.norm y ≤ r ^ finrank ℚ K := by
  rw [mixedEmbedding.norm_apply, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg ..) _)
    fun w _ => pow_le_pow_left₀ (normAtPlace_nonneg ..) (norm_le_iff_normAtPlace.1 h w) _

theorem finprod_le {x : Idele K} (h : x.1 ∈ integral K) (S : Finset (Place K)) : ∏ᶠ v, ‖ev v x.1‖ ≤ ∏ v ∈ S, ‖ev v x.1‖ := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := S ∪ (eventually_cofinite.1 (eventually_unit x)).toFinset) (fun v => ‖ev v x.1‖)
    fun v m => Finset.mem_union_right _ ((Finite.mem_toFinset _).2 m)]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left (fun _ _ => norm_nonneg _) fun v _ _ => h v

theorem inorm_le {x : Idele K} (h : x.1 ∈ cube K r) (S : Finset (Place K)) : inorm x ≤ r ^ finrank ℚ K * ∏ v ∈ S, ‖ev v x.1‖ := by
  rw [inorm_eq]
  exact mul_le_mul (mixedNorm_le h.1) (finprod_le h.2 S) (finprod_nonneg fun _ => norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans h.1) _)

theorem eq_zero_of_mem_cube {a : K} (h : algebraMap K _ a ∈ cube K r) (l : r < 1) : a = 0 := by
  by_contra n
  exact (pow_lt_one₀ ((norm_nonneg _).trans h.1) l (finrank_pos (R := ℚ) (M := K)).ne').not_ge
    (by simpa using inorm_le (x := diag (.mk0 a n)) h ∅)

theorem finite_of_isCompact {C : Set (Adele K)} (h : IsCompact C) : (algebraMap K _ ⁻¹' C).Finite := by
  refine h.induction_on (p := fun C => (algebraMap K (Adele K) ⁻¹' C).Finite) finite_empty (fun _ _ s f => f.subset (preimage_mono s))
    (fun _ _ => Finite.union) fun z _ => ⟨(· - z) ⁻¹' cube K (1 / 3), mem_nhdsWithin_of_mem_nhds
      ((continuous_sub_right z).tendsto' z 0 (sub_self z) (cube_mem_nhds (by norm_num))), Subsingleton.finite fun a p b q => ?_⟩
  exact sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 3 + 1 / 3) (by simpa using sub_mem_cube p q) (by norm_num))

end GaussianFoundations.Ideles
end
end

-- Zeros/HarmonicAnalysis/Haar.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Measure Filter Topology Set
variable (Z : Flow)

def haar : Measure Z.ker := haarMeasure ⊤

instance : IsHaarMeasure (haar Z) := isHaarMeasure_haarMeasure _
instance : IsProbabilityMeasure (haar Z) := ⟨haarMeasure_self⟩

instance : IsMulRightInvariant (haar Z) := ⟨fun g => by
  have : IsProbabilityMeasure ((haar Z).map (· * g)) := ⟨by rw [map_apply (by fun_prop) .univ]; simp⟩
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

instance : IsInvInvariant (haar Z) := ⟨by
  rw [haarMeasure_unique (haar Z).inv ⊤]
  change _ • haar Z = _
  simp⟩

def toKer : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase

theorem continuous_toKer : Continuous (toKer Z) := Z.continuous_phase.subtype_mk _
theorem coe_toKer (z : Z) : (toKer Z z : Z) = Z.phase z := rfl
@[simp] theorem pos_coe_ker (g : Z.ker) : Z.pos g = 0 := g.2
@[simp] theorem toKer_coe (g : Z.ker) : toKer Z g = g := by ext; simp [coe_toKer, Z.phase_apply]
@[simp] theorem toKer_real (t : ℝ) : toKer Z (Z.real t) = 1 := by ext; simp [coe_toKer, Z.phase_apply, Z.real_neg]

def split : ℝ × Z.ker ≃ₜ Z where
  toFun p := Z.real p.1 * p.2
  invFun z := (Z.pos z, toKer Z z)
  left_inv _ := by simp
  right_inv := Z.real_mul_phase
  continuous_toFun := (Z.continuous_real.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := Z.continuous_pos.prodMk (continuous_toKer Z)

@[simp] theorem split_apply (p) : split Z p = Z.real p.1 * p.2 := rfl

theorem measurePreserving_split : MeasurePreserving (split Z) (volume.prod (haar Z)) volume := by
  have m : MeasurePreserving (split Z) (volume.prod (haar Z)) _ := ⟨(split Z).measurable, rfl⟩
  have : IsMulLeftInvariant ((volume.prod (haar Z)).map (split Z)) := ⟨(split Z).surjective.forall.2 fun p =>
    (m.of_semiconj ((measurePreserving_add_left volume p.1).prod (measurePreserving_mul_left (haar Z) p.2)) (fun q => by
      change Z.real (p.1 + q.1) * (p.2 * q.2) = Z.real p.1 * p.2 * (Z.real q.1 * q.2)
      simp only [Z.real_add, mul_assoc, Z.real_comm q.1]) (by fun_prop)).map_eq⟩
  refine ⟨m.1, Z.eq_volume _ ⟨Z.measurable_pos, ?_⟩⟩
  simp [Measure.map_map Z.measurable_pos m.1, Function.comp_def]

variable {Z} {E : Type*} [NormedAddCommGroup E]

theorem integrable_haar {c : Z.ker → E} (h : Continuous c) : Integrable c (haar Z) := h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_split {f : Z → E} : Integrable (fun p : ℝ × Z.ker => f (Z.real p.1 * p.2)) (volume.prod (haar Z)) ↔ Integrable f :=
  (measurePreserving_split Z).integrable_comp_emb (split Z).measurableEmbedding

theorem lintegral_split {f : Z → ENNReal} (m : Measurable f) : ∫⁻ z, f z = ∫⁻ ξ, ∫⁻ g, f (Z.real ξ * g) ∂haar Z := by
  rw [← (measurePreserving_split Z).lintegral_comp m]; exact lintegral_prod _ (m.comp (split Z).measurable).aemeasurable

theorem integrable_comp_pos {φ : ℝ → E} (h : Integrable φ) : Integrable fun z => φ (Z.pos z) :=
  Z.measurePreserving_pos.integrable_comp_of_integrable h

theorem hasCompactSupport_comp_pos {φ : ℝ → E} (h : HasCompactSupport φ) : HasCompactSupport fun z => φ (Z.pos z) :=
  .intro (Z.isCompact_preimage_pos h) fun _ => image_eq_zero_of_notMem_tsupport (f := φ)

variable [NormedSpace ℝ E]

theorem integral_eq_prod (f : Z → E) : ∫ z, f z = ∫ p : ℝ × Z.ker, f (Z.real p.1 * p.2) ∂volume.prod (haar Z) :=
  ((measurePreserving_split Z).integral_comp (split Z).measurableEmbedding f).symm

theorem integral_split {f : Z → E} (h : Integrable f) : ∫ z, f z = ∫ ξ, ∫ g, f (Z.real ξ * g) ∂haar Z := by
  rw [integral_eq_prod, integral_prod _ (integrable_split.2 h)]

theorem integral_split' {f : Z → E} (h : Integrable f) : ∫ z, f z = ∫ g, (∫ ξ, f (Z.real ξ * g)) ∂haar Z := by
  rw [integral_eq_prod, integral_prod_symm _ (integrable_split.2 h)]

theorem integral_pos_mul {𝕜 : Type*} [RCLike 𝕜] (φ : ℝ → 𝕜) {c : Z → 𝕜} (h : ∀ t z, c (Z.real t * z) = c z) :
    ∫ z, φ (Z.pos z) * c z = (∫ ξ, φ ξ) * ∫ g, c g ∂haar Z := by
  rw [integral_eq_prod, ← integral_prod_mul]; simp [h]

theorem integral_comp_pos (φ : ℝ → E) : ∫ z, φ (Z.pos z) = ∫ ξ, φ ξ := by simp [integral_eq_prod, integral_fun_fst]

theorem continuous_mean {X : Type*} [TopologicalSpace X] {f : X → Z.ker → E} (h : Continuous fun p : X × Z.ker => f p.1 p.2) :
    Continuous fun x => ∫ g, f x g ∂haar Z :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ h.continuousOn (by simp))

end GaussianFoundations.Zeros
end
end

-- Sheaves/Reduction/Primes.lean
section
noncomputable section
namespace GaussianFoundations.Reduction
variable {L : Lin} [Ranked L] [Degrees L] {ι P : Type} [Finite ι] (π : PrimeDivisors L P) {Δ : P → ℝ} {s : Finset P} {X Y : L.Sub ι}

theorem posDiv_prime (p : P) {t : ℝ} (h : 0 < t) : PosDiv (t • π.div p) := .smul ⟨π.div_nonneg p, by simp [π.divisorDegree_div]⟩ h
theorem prime_nonneg (p : P) {t : ℝ} (h : 0 ≤ t) : 0 ≤ t • π.div p := fun x => mul_nonneg h (π.div_nonneg p x)

theorem prime_inf {p q : P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : p ≠ q) : a • π.div p ⊓ b • π.div q = 0 := by
  refine le_antisymm (fun x => ?_) (le_inf (prime_nonneg π p ha) (prime_nonneg π q hb))
  have : min ((π.div p).1 x) ((π.div q).1 x) = 0 := congrArg (·.1 x) (π.div_inf n)
  obtain ⟨e, -⟩ | ⟨e, -⟩ := min_eq_iff.1 this <;> simp [e]

theorem mul_distAt_primes (h : ∀ p ∈ s, 0 ≤ Δ p) (X Y : L.Sub ι) :
    (∑ p ∈ s, Δ p) * distAt (∑ p ∈ s, Δ p • π.div p) X Y = ∑ p ∈ s, Δ p * distAt (Δ p • π.div p) X Y := by
  simpa [π.divisorDegree_div] using mul_distAt_sum X Y (fun p m => prime_nonneg π p (h p m)) fun p m q m' => prime_inf π (h p m) (h q m')

theorem liouville (h : ∀ p ∈ s, 0 ≤ Δ p) (hX : Bdl X) (hY : Bdl Y) :
    ∑ p ∈ s, Δ p * (dist X Y - distAt (Δ p • π.div p) X Y) ≤ 2 * ht X + 2 * ht Y := by
  simpa [π.divisorDegree_div] using sum_distAt_liouville (fun p m => prime_nonneg π p (h p m)) (fun p m q m' => prime_inf π (h p m) (h q m')) hX hY

end GaussianFoundations.Reduction
end
end

