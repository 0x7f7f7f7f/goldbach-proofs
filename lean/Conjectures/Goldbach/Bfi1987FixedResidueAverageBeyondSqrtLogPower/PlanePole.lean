import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneCube
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneNorm
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
The cube estimates include adaptations from OpenAI's Quasipolynomial
Bounds for Arithmetic Progressions (Apache-2.0),
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions
via the ordinary-chowla port of Vlado Vojdanovski and
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785/OAI/Combinatorics/Progressions .
Source portions include Estimates/ComplexFiniteMeans, Estimates/CorrelationDerivative,
Polynomial/PhasePreservingCauchySchwarz, Estimates/ShiftTestingGowers,
Geometry/BoxDifferenceHom and BoxCornerMean, Geometry/SupportedCubeEquivTransport
and Estimates/BooleanCubeProduct.
-/

/- BilinearSampling.PolePolynomial -/
section
/-! # A single isolated reciprocal pole suffices for the zero count -/

namespace Sampling
open Finset
open scoped Classical

section
noncomputable section

open Polynomial
namespace Poles

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def numerator (t c : ι → K) : K[X] :=
  ∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (X + C (t j))

theorem numerator_degree (t c : ι → K) :
    (numerator t c).natDegree ≤ Fintype.card ι - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simp

theorem numerator_ne {t c : ι → K} {a : ι} (ha : c a ≠ 0)
    (ht : ∀ i, i ≠ a → t i ≠ t a) : numerator t c ≠ 0 := by
  have hn : (numerator t c).eval (-t a) ≠ 0 := by
    rw [numerator, eval_finsetSum, sum_eq_single a]
    · rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero ha (prod_ne_zero_iff.mpr fun i hi => ?_)
      rw [eval_add, eval_X, eval_C, Ne, neg_add_eq_zero]
      exact fun h => ht i (mem_erase.mp hi).1 h.symm
    · intro i _ hi
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩),
        mul_zero]
      simp
    · simp
  intro he
  simp [he] at hn

theorem numerator_eval (t c : ι → K) {x : K} (hx : ∀ i, x + t i ≠ 0) :
    (numerator t c).eval x =
      (∑ i, c i * (x + t i)⁻¹) * ∏ j, (x + t j) := by
  rw [numerator,eval_finsetSum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_mul,eval_C,eval_prod,eval_add,eval_X]
  rw [← mul_prod_erase Finset.univ (fun j => x + t j) (mem_univ i),
    mul_assoc, ← mul_assoc (x + t i)⁻¹, inv_mul_cancel₀ (hx i), one_mul]

theorem zero_count [Fintype K] {t c : ι → K} {a : ι} (ha : c a ≠ 0)
    (ht : ∀ i, i ≠ a → t i ≠ t a) :
    (Finset.univ.filter fun x : K =>
      (∀ i, x + t i ≠ 0) ∧ (∑ i, c i * (x + t i)⁻¹) = 0).card ≤ Fintype.card ι - 1 := by
  refine le_trans (card_le_degree_of_subset_roots (p := numerator t c) ?_) (numerator_degree _ _)
  intro x hx
  obtain ⟨h,h'⟩ := (mem_filter.mp (show x ∈ Finset.univ.filter (fun x : K =>
    (∀ i, x + t i ≠ 0) ∧ (∑ i, c i * (x + t i)⁻¹) = 0) from hx)).2
  rw [mem_roots (numerator_ne ha ht), IsRoot, numerator_eval t c h, h', zero_mul]

end Poles

end
end
end Sampling
end

/- BilinearSampling.CubeCollision -/
section
/-! # Averaging the zeros of a reciprocal difference over all steps -/

namespace Sampling
open Finset Real
open scoped Classical

section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}

def shiftMap (ω : Fin k → Bool) : (Fin k → G) →+ G where
  toFun h := cubeShift h ω
  map_zero' := by simp [cubeShift]
  map_add' h g := by
    unfold cubeShift
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases hi : ω i <;> simp

omit [Fintype G] in
theorem shift_surjective {ω : Fin k → Bool} (h : ω ≠ fun _ => false) :
    Function.Surjective (shiftMap (G := G) ω) := by
  obtain ⟨i,hi⟩ : ∃ i, ω i = true := by
    by_contra! h'
    exact h (funext fun i => by simpa using h' i)
  intro x
  refine ⟨(fun j => if j = i then x else 0), ?_⟩
  rw [show ∀ v, shiftMap (G := G) ω v = cubeShift v ω from fun _ => rfl]
  rw [cubeShift, sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    simp [hj]
  · simp

def collisions (h : Fin k → G) : ℝ :=
  ∑ ω ∈ Finset.univ.erase (fun _ : Fin k => false),
    if cubeShift h ω = 0 then (1:ℝ) else 0

theorem collisions_mean (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    (𝔼 h : Fin k → G, collisions h) ≤ (2:ℝ)^k / Fintype.card G := by
  unfold collisions
  rw [expect_sum_comm]
  have hw (ω : Fin k → Bool) (ho : ω ≠ (fun _ => false)) :
      (𝔼 h : Fin k → G, if cubeShift h ω = 0 then (1:ℝ) else 0) = 1 / Fintype.card G := by
    refine (expect_quotient (shiftMap ω) (shift_surjective ho)
      (fun x : G => if x = 0 then (1:ℝ) else 0)).trans ?_
    simp
  refine (sum_congr rfl (fun ω h => hw ω (mem_erase.mp h).1)).le.trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans ?_
  simp [div_eq_mul_inv]

variable {K : Type*} [Field K] [Fintype K]

def rootTest (c : (Fin k → Bool) → K) (h : Fin k → K) (x : K) : Prop :=
  (∀ ω, x + cubeShift h ω ≠ 0) ∧ (∑ ω, c ω * (x + cubeShift h ω)⁻¹) = 0

theorem roots_given_steps {c : (Fin k → Bool) → K} (hc : c (fun _ => false) ≠ 0)
    (h : Fin k → K) :
    (𝔼 x, if rootTest c h x then (1:ℝ) else 0) ≤
      (2:ℝ)^k / Fintype.card K + collisions h := by
  by_cases hu : ∀ ω, ω ≠ (fun _ => false) → cubeShift h ω ≠ cubeShift h (fun _ => false)
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => by split <;> simp)
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcard := (zero_count hc hu).trans (Nat.sub_le _ _)
    change ((Finset.univ.filter (rootTest c h)).card:ℝ) ≤ (2:ℝ)^k
    have hv : (Finset.univ.filter (rootTest c h)) =
        (Finset.univ.filter fun x : K => (∀ i, x + cubeShift h i ≠ 0) ∧
          (∑ i, c i * (x + cubeShift h i)⁻¹) = 0) := by
      ext x
      simp only [mem_filter, rootTest]
    rw [hv]
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  · push Not at hu
    obtain ⟨ω,hω,he⟩ := hu
    rw [cubeShift_false] at he
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hm := single_le_sum (f := fun ω => if cubeShift h ω = 0 then (1:ℝ) else 0)
      (s := Finset.univ.erase (fun _ => false)) (fun _ _ => by split <;> simp)
      (mem_erase.mpr ⟨hω,mem_univ _⟩)
    rw [ite_eq_left he] at hm
    exact (expect_le_expect (fun _ _ => by split <;> norm_num)).trans
      ((Fintype.expect_const (1:ℝ)).le.trans hm)

theorem roots_average {c : (Fin k → Bool) → K} (hc : c (fun _ => false) ≠ 0) :
    (𝔼 h, 𝔼 x, if rootTest c h x then (1:ℝ) else 0) ≤ 2 * (2:ℝ)^k / Fintype.card K := by
  refine (expect_le_expect (fun h _ => roots_given_steps hc h)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact (add_le_add le_rfl (collisions_mean k K)).trans_eq (by ring)

end Poles

end
end
end Sampling
end

/- BilinearSampling.ReciprocalPhase -/
section
/-! # A scalar average of the complete reciprocal cube -/

namespace Sampling
open Finset Real
open scoped Classical

section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

def spike (ψ : AddChar K ℂ) (a x : K) : ℂ :=
  if x = 0 then 0 else ψ (a * x⁻¹)

def sign (K : Type*) [Field K] (ω : Fin k → Bool) : K :=
  (-1) ^ booleanWeight ω

theorem conjugate_echo (ψ : AddChar K ℂ) (z : K) (j : ℕ) :
    conjugationPower j (ψ z) = ψ ((-1)^j * z) := by
  induction j with
  | zero => simp [conjugationPower]
  | succ j ih =>
    rw [conjugationPower, RingHom.comp_apply, ih, pow_succ', neg_one_mul, neg_mul,
      AddChar.map_neg_eq_conj]

omit [Fintype K] in
theorem echo_sum {ι : Type*} (ψ : AddChar K ℂ) (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem cube_signal (ψ : AddChar K ℂ) (a : K) (h : Fin k → K) (x : K)
    (hx : ∀ ω, x + cubeShift h ω ≠ 0) :
    mixedCubeProduct (fun _ => spike ψ a) h x =
      ψ (a * ∑ ω, sign K ω * (x + cubeShift h ω)⁻¹) := by
  rw [mul_sum, echo_sum, mixedCubeProduct]
  refine prod_congr rfl fun ω _ => ?_
  rw [spike, ite_eq_right (hx ω), conjugate_echo, sign, mul_left_comm]

theorem average_signal {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (h : Fin k → K) (x : K) :
    (𝔼 a, (mixedCubeProduct (fun _ => spike ψ a) h x).re) =
      if rootTest (sign K) h x then 1 else 0 := by
  rw [← expect_re, Fintype.expect_eq_sum_div_card]
  by_cases hx : ∀ ω, x + cubeShift h ω ≠ 0
  · simp_rw [cube_signal ψ _ h x hx]
    rw [AddChar.sum_mulShift _ hψ]
    have hn : (Fintype.card K:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ht : (∑ ω, sign K ω * (x + cubeShift h ω)⁻¹) = 0
    · simp [rootTest,hx,ht,hn]
    · simp [rootTest,hx,ht]
  · have hb := hx
    push Not at hb
    obtain ⟨ω,hω⟩ := hb
    have hz (a : K) : mixedCubeProduct (fun _ => spike ψ a) h x = 0 := by
      exact prod_eq_zero (mem_univ ω) (by simp [spike,hω])
    simp [hz,rootTest,hx]

theorem spike_average {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (k : ℕ) :
    (𝔼 a, (gowersMoment k (spike ψ a)).re) ≤ 2 * (2:ℝ)^k / Fintype.card K := by
  have hw (a : K) : gowersMoment k (spike ψ a) =
      𝔼 h : Fin k → K, 𝔼 x, mixedCubeProduct (fun _ => spike ψ a) h x := by
    rw [← mixedGowersMoment_eq_expect_cube, mixedGowersMoment_const]
  simp_rw [hw, expect_re]
  rw [expect_comm]
  refine le_trans (expect_le_expect (fun h _ => ?_))
    (roots_average (c := sign (k := k) K) (by simp [sign]))
  rw [expect_comm]
  simp only [average_signal hψ, le_refl]

end Poles

end
end
end Sampling
end

/- BilinearSampling.CubeScalar -/
section
/-! # All nonzero scalars have the same complete reciprocal moment -/

namespace Sampling
open Finset Real
open scoped Classical

section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem scale_spike (ψ : AddChar K ℂ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    gowersMoment k (spike ψ a) = gowersMoment k (spike ψ b) := by
  let φ := AddMonoidHom.mulLeft (b/a)
  have he : Function.Surjective φ := by
    intro x
    exact ⟨(b/a)⁻¹ * x, mul_inv_cancel_left₀ (div_ne_zero hb ha) x⟩
  rw [← moment_quotient φ he k (spike ψ b)]
  congr 1
  funext x
  change _ = spike ψ b (b/a * x)
  by_cases hx : x = 0
  · simp [hx,spike]
  simp only [spike,ite_eq_right hx,ite_eq_right (mul_ne_zero (div_ne_zero hb ha) hx)]
  congr 1
  field_simp

theorem scalar_cost (a : K) (ha : a ≠ 0) {ψ : AddChar K ℂ} (k : ℕ) :
    (gowersMoment (k+1) (spike ψ a)).re ≤
      2 * 𝔼 b, (gowersMoment (k+1) (spike ψ b)).re := by
  let F (b : K) := (gowersMoment (k+1) (spike ψ b)).re
  have hn : (0:ℝ) < Fintype.card K := by positivity
  have h2 : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have he : (Fintype.card K:ℝ) - 1 = ((Finset.univ.erase (0:K)).card:ℝ) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, le_div_iff₀ hn]
  calc
    _ ≤ 2 * (((Fintype.card K:ℝ) - 1) * F a) := by
      change F a * _ ≤ _
      nlinarith [show 0 ≤ F a from gowersMoment_re_nonneg k _]
    _ = 2 * ∑ b ∈ Finset.univ.erase (0:K), F b := by
      rw [he, ← nsmul_eq_mul, ← sum_const]
      exact congrArg _ (sum_congr rfl fun b hb => congrArg Complex.re
        (scale_spike ψ ha (mem_erase.mp hb).1 (k+1)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => gowersMoment_re_nonneg k _)) (by norm_num)

theorem spike_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    ‖gowersMoment (k+1) (spike ψ a)‖ ≤ 2^(k+3) / (Fintype.card K:ℝ) := by
  rw [norm_gowersMoment]
  refine (scalar_cost a ha k).trans
    ((mul_le_mul_of_nonneg_left (spike_average hψ (k+1)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

end Poles

end
end
end Sampling
end

/- KloostermanComplements.Strands -/
section
/-! # Successive independent translations in two groups of coordinates -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Rectangles
open Sampling.Cubes Sampling.Poles
open scoped BigOperators

/-- The first block, prepended to the second one. -/
def front (m : ℕ) : (j : ℕ) → Fin j → Fin (m+j)
  | 0, i => i.elim0
  | j+1, i => (Fin.cons 0 (fun u : Fin j => (front m j u).succ) : Fin (j+1) → Fin (m+(j+1))) i

/-- Where a coordinate of the second block ends up. -/
def back (m : ℕ) : (j : ℕ) → Fin m → Fin (m+j)
  | 0, i => i
  | j+1, i => (back m j i).succ

variable {K : Type*} [AddCommGroup K] {m j : ℕ}

def slides (j : ℕ) (f : K → (Fin m → K) → ℂ) (u : K) (t : Fin (m+j) → K) : ℂ :=
  f (u + ∑ i, t (front m j i)) (fun i => t (back m j i))

theorem slides_zero (f : K → (Fin m → K) → ℂ) (u : K) (t : Fin m → K) :
    slides 0 f u t = f u t := by simp [slides,back]

theorem slides_cons (f : K → (Fin m → K) → ℂ) (u a : K) (t : Fin (m+j) → K) :
    slides (j+1) f u (Fin.cons a t) = slides j f (u+a) t := by
  simp only [slides, Fin.sum_univ_succ, front, back, Fin.cons_zero, Fin.cons_succ, add_assoc]

def vary (f : K → (Fin m → K) → ℂ) (d x : K) (z : Fin m → K) :=
  f x z * star (f (x+d) z)

theorem tail_slide (f : K → (Fin m → K) → ℂ) (u a b : K) :
    boxTailPhase (slides (j+1) f u) a b = slides j (vary f (b-a)) (u+a) := by
  funext t
  rw [boxTailPhase, slides_cons, slides_cons]
  simp only [slides,vary]
  rw [show u + a + (∑ i, t (front m j i)) + (b-a) =
      u + b + ∑ i, t (front m j i) by abel]

variable [Fintype K]

theorem step_average (u : K) (f : K → K → ℂ) :
    (𝔼 a, 𝔼 b, f (b-a) (u+a)) = 𝔼 d, 𝔼 x, f d x := by
  calc
    _ = 𝔼 a, 𝔼 d, f d (u+a) := by
      refine expect_congr rfl fun a _ => ?_
      exact Fintype.expect_equiv (Equiv.subRight a) _ _ (fun b => rfl)
    _ = _ := by
      rw [expect_comm]
      exact expect_congr rfl fun d _ => expect_translate (f d) u

theorem slide_step (f : K → (Fin m → K) → ℂ) (u : K) :
    boxPhaseMoment (m+(j+1)) (slides (j+1) f u) =
    𝔼 d, 𝔼 x, boxPhaseMoment (m+j) (slides j (vary f d) x) := by
  change boxPhaseMoment (m+j+1) (slides (j+1) f u) = _
  rw [boxPhaseMoment_succ]
  simp only [tail_slide]
  exact step_average u (fun d x => boxPhaseMoment (m+j) (slides j (vary f d) x))

def stripe (f : K → (Fin m → K) → ℂ) (h : Fin j → K) (x : K) (z : Fin m → K) : ℂ :=
  mixedCubeProduct (fun _ x => f x z) h x

omit [Fintype K] in
theorem stripe_cons (f : K → (Fin m → K) → ℂ) (h : Fin j → K) (x d : K) :
    stripe f (Fin.cons d h) x = stripe (vary f d) h x := by
  funext z
  rw [stripe, stripe, mixedCubeProduct_cons]
  exact (mixedCubeProduct_crossDerivative (fun _ x => f x z) (fun _ x => f x z) d h x).symm

theorem slide_average (j : ℕ) (f : K → (Fin m → K) → ℂ) :
    (𝔼 u, boxPhaseMoment (m+j) (slides j f u)) =
    𝔼 h : Fin j → K, 𝔼 x, boxPhaseMoment m (stripe f h x) := by
  induction j generalizing f with
  | zero =>
    simp only [show ∀ x, slides 0 f x = f x from fun x => funext (slides_zero f x),
      show ∀ (h : Fin 0 → K) x, stripe f h x = f x from
        fun h x => funext fun z => by simp [stripe], Fintype.expect_const]
    rfl
  | succ j ih =>
    simp only [slide_step, Fintype.expect_const]
    rw [expect_fin_cons (fun h : Fin (j+1) → K => 𝔼 x, boxPhaseMoment m (stripe f h x))]
    simp_rw [stripe_cons]
    exact expect_congr rfl fun d _ => ih (vary f d)

theorem slide_cubes (hj : 0 < j) (f : K → (Fin m → K) → ℂ) (u : K) :
    boxPhaseMoment (m+j) (slides j f u) =
    𝔼 h : Fin j → K, 𝔼 x, boxPhaseMoment m (stripe f h x) := by
  rw [← slide_average]
  cases j with
  | zero => omega
  | succ j => simp only [slide_step, Fintype.expect_const]

section Joining
variable {α : Type*}

def join (b : Fin m → α) : {j : ℕ} → (Fin j → α) → Fin (m+j) → α
  | 0, _ => b
  | j+1, a => Fin.cons (a 0) (join b (j := j) (fun i => a i.succ))

@[simp] theorem join_front (a : Fin j → α) (b : Fin m → α) (i : Fin j) :
    join b a (front m j i) = a i := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    cases i using Fin.cases with
    | zero => simp [join, front]
    | succ i => simpa only [join,front,Fin.cons_succ] using ih (fun i => a i.succ) i

@[simp] theorem join_back (a : Fin j → α) (b : Fin m → α) (i : Fin m) :
    join b a (back m j i) = b i := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [join,back,Fin.cons_succ] using ih (fun i => a i.succ)

theorem covered (i : Fin (m+j)) :
    (∃ h, i = front m j h) ∨ ∃ h, i = back m j h := by
  induction j with
  | zero => exact Or.inr ⟨i,rfl⟩
  | succ j ih =>
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨0,rfl⟩
    | succ i =>
      rcases ih i with ⟨h,rfl⟩ | ⟨h,rfl⟩
      · exact Or.inl ⟨h.succ,by simp [front]⟩
      · exact Or.inr ⟨h,rfl⟩

theorem prod_halves [CommMonoid α] (m j : ℕ) (f : Fin (m+j) → α) :
    (∏ i, f i) = (∏ i, f (front m j i)) * ∏ i, f (back m j i) := by
  induction j with
  | zero => simp [back]
  | succ j ih =>
    refine (Fin.prod_univ_succ (n := m+j) f).trans ?_
    rw [ih, Fin.prod_univ_succ (n := j)]
    simp only [front, back, Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem sum_halves [AddCommMonoid α] (m j : ℕ) (f : Fin (m+j) → α) :
    (∑ i, f i) = (∑ i, f (front m j i)) + ∑ i, f (back m j i) := by
  induction j with
  | zero => simp [back]
  | succ j ih =>
    refine (Fin.sum_univ_succ (n := m+j) f).trans ?_
    rw [ih, Fin.sum_univ_succ (n := j)]
    simp only [front, back, Fin.cons_zero, Fin.cons_succ, add_assoc]

end Joining

end Rectangles

end
end
end Complements
end

/- KloostermanComplements.TwoAxes -/
section
/-! # An exact formula for the box moment of a two-variable phase -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Rectangles
open Sampling.Cubes Sampling.Poles
open scoped BigOperators

variable {K : Type*} [AddCommGroup K] [Fintype K] {m j : ℕ}

theorem one_step (j : ℕ) (g : K → ℂ) (u : K) :
    boxPhaseMoment (j+1) (fun t : Fin (j+1) → K => g (u + ∑ i, t i)) =
    𝔼 d, 𝔼 x, boxPhaseMoment j
      (fun t : Fin j → K => multiplicativeDerivative g d (x + ∑ i, t i)) := by
  rw [boxPhaseMoment_succ, ← step_average u (fun d x => boxPhaseMoment j
    (fun t : Fin j → K => multiplicativeDerivative g d (x + ∑ i, t i)))]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => congrArg _ ?_
  funext t
  simp only [boxTailPhase, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    multiplicativeDerivative]
  rw [show (u+a) + (∑ i, t i) + (b-a) = u+(b+∑ i, t i) by abel, add_assoc]

theorem one_average (j : ℕ) (g : K → ℂ) :
    (𝔼 u, boxPhaseMoment j (fun t : Fin j → K => g (u + ∑ i, t i))) =
      gowersMoment j g := by
  induction j generalizing g with
  | zero => simp [boxPhaseMoment_zero, gowersMoment]
  | succ j ih =>
    simp only [one_step, Fintype.expect_const]
    rw [gowersMoment]
    exact expect_congr rfl fun d _ => ih (multiplicativeDerivative g d)

theorem one_cubes (hj : 0 < j) (g : K → ℂ) (u : K) :
    boxPhaseMoment j (fun t : Fin j → K => g (u + ∑ i, t i)) = gowersMoment j g := by
  rw [← one_average]
  cases j with
  | zero => omega
  | succ j => simp only [one_step, Fintype.expect_const]

/-- Each column in the first block moves only the first argument of F.
Each column in the second block moves only the second argument. -/
def panel (m j : ℕ) (F : K → K → ℂ) (u v : K) (t : Fin (m+j) → K) :=
  F (u+∑ i, t (front m j i)) (v+∑ i, t (back m j i))

def differenced (F : K → K → ℂ) (h : Fin j → K) (x y : K) :=
  mixedCubeProduct (fun _ x => F x y) h x

theorem panel_moment (hm : 0 < m) (hj : 0 < j) (F : K → K → ℂ) (u v : K) :
    boxPhaseMoment (m+j) (panel m j F u v) =
    𝔼 h : Fin j → K, 𝔼 x, gowersMoment m (differenced F h x) := by
  let f (x : K) (t : Fin m → K) := F x (v+∑ i, t i)
  change boxPhaseMoment (m+j) (slides j f u) = _
  rw [slide_cubes hj]
  exact expect_congr rfl fun h _ => expect_congr rfl fun x _ =>
    one_cubes hm (differenced F h x) v

end Rectangles

end
end
end Complements
end

/- KloostermanComplements.ProductPole -/
section
/-! # Complete rectangular differences of the inverse of a product -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Rectangles
open Sampling.Cubes Sampling.Poles
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] {m j : ℕ} {ψ : AddChar K ℂ} {c : K}

/-- The product phase is set to zero on either axis. -/
def kernel (ψ : AddChar K ℂ) (c x y : K) : ℂ :=
  if x*y = 0 then 0 else ψ (c/(x*y))

theorem kernel_bound (ψ : AddChar K ℂ) (c x y : K) : ‖kernel ψ c x y‖ ≤ 1 := by
  unfold kernel
  split <;> simp [AddChar.norm_apply]

omit [Fintype K] in
theorem kernel_row (ψ : AddChar K ℂ) (c : K) {y : K} (hy : y ≠ 0) :
    (fun x => kernel ψ c x y) = spike ψ (c/y) := by
  funext x
  simp [kernel, spike, hy, div_eq_mul_inv, mul_comm, mul_assoc]

def alternating (h : Fin j → K) (x : K) :=
  ∑ ω, Sampling.Poles.sign K ω * (x + cubeShift h ω)⁻¹

theorem no_horizontal_pole (ψ : AddChar K ℂ) (c : K) (h : Fin j → K) (x : K)
    (hx : ∀ ω, x + cubeShift h ω ≠ 0) :
    differenced (kernel ψ c) h x = spike ψ (c * alternating h x) := by
  funext y
  by_cases hy : y = 0
  · subst y
    rw [differenced, mixedCubeProduct, prod_eq_zero (mem_univ (fun _ => false)) (by simp [kernel])]
    simp [spike]
  · change mixedCubeProduct (fun _ => fun t => kernel ψ c t y) h x = _
    rw [kernel_row ψ c hy, cube_signal ψ _ h x hx, spike, ite_eq_right hy, alternating]
    congr 1
    rw [div_eq_mul_inv, mul_right_comm]

omit [Fintype K] in
theorem at_horizontal_pole (ψ : AddChar K ℂ) (c : K) (h : Fin j → K) (x : K)
    (hx : ¬∀ ω, x + cubeShift h ω ≠ 0) :
    differenced (kernel ψ c) h x = fun _ => 0 := by
  push Not at hx
  obtain ⟨ω,hω⟩ := hx
  funext y
  rw [differenced, mixedCubeProduct, prod_eq_zero (mem_univ ω) (by simp [kernel,hω])]

theorem zero_moment (m : ℕ) :
    gowersMoment m (fun _ : K => 0) = 0 := by
  induction m with
  | zero => simp [gowersMoment]
  | succ m ih =>
    rw [gowersMoment]
    have hz (d : K) : multiplicativeDerivative (fun _ : K => 0) d = fun _ => 0 := by
      funext y
      simp [multiplicativeDerivative]
    simp_rw [hz, ih]
    exact Fintype.expect_const _

theorem slice_bound (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hm : 0 < m)
    (h : Fin j → K) (x : K) :
    (gowersMoment m (differenced (kernel ψ c) h x)).re ≤
      (if rootTest (Sampling.Poles.sign K) h x then (1:ℝ) else 0) +
        2^(m+2) / (Fintype.card K:ℝ) := by
  by_cases hx : ∀ ω, x + cubeShift h ω ≠ 0
  · rw [no_horizontal_pole ψ c h x hx]
    by_cases hz : alternating h x = 0
    · rw [ite_eq_left (show rootTest (Sampling.Poles.sign K) h x from ⟨hx,hz⟩)]
      refine (Complex.re_le_norm _).trans ((Sampling.moment_trivial m ?_).trans ?_)
      · intro y
        unfold spike
        split <;> simp [AddChar.norm_apply]
      · exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right (fun H => hz H.2), zero_add]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact (Complex.re_le_norm _).trans (spike_bound hψ (mul_ne_zero hc hz) k)
  · rw [at_horizontal_pole ψ c h x hx, zero_moment, ite_eq_right (fun H => hx H.1)]
    simp only [Complex.zero_re, zero_add]
    positivity

theorem kernel_mean (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hm : 0 < m)
    (hj : 0 < j) (u v : K) :
    (boxPhaseMoment (m+j) (panel m j (kernel ψ c) u v)).re ≤
      (2*2^j + 2^(m+2) : ℝ) / Fintype.card K := by
  rw [panel_moment hm hj]
  simp only [expect_re]
  refine (expect_le_expect (fun h _ => expect_le_expect (fun x _ =>
    slice_bound hψ hc hm h x))).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const]
  rw [add_div]
  exact add_le_add (roots_average (c := Sampling.Poles.sign (k := j) K) (by simp [Sampling.Poles.sign])) le_rfl

/-- Unequal numbers of factors on the two axes are allowed. -/
theorem kernel_cancellation (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hm : 0 < m)
    (hj : 0 < j) (u v : K) (W : Fin (m+j) → (Fin (m+j) → K) → ℂ)
    (hw : ∀ i t, ‖W i t‖ ≤ 1) (hmiss : ∀ i, MissesBoxCoordinate (W i) i) :
    ‖𝔼 t, panel m j (kernel ψ c) u v t * ∏ i, W i t‖ ^ (2 ^ (m+j)) ≤
      (2*2^j + 2^(m+2) : ℝ) / Fintype.card K := by
  exact (boxTest_cauchySchwarz_of_pos (by omega : 0 < m+j) _ W hw hmiss).trans
    (kernel_mean hψ hc hm hj u v)

theorem balanced_cancellation (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hj : 0 < j)
    (u v : K) (W : Fin (j+j) → (Fin (j+j) → K) → ℂ)
    (hw : ∀ i t, ‖W i t‖ ≤ 1) (hmiss : ∀ i, MissesBoxCoordinate (W i) i) :
    ‖𝔼 t, panel j j (kernel ψ c) u v t * ∏ i, W i t‖ ^ (4 ^ j) ≤
      (6*2^j : ℝ) / Fintype.card K := by
  have H := kernel_cancellation hψ hc hj hj u v W hw hmiss
  rw [pow_add, ← mul_pow, show (2:ℕ)*2 = 4 by decide] at H
  exact H.trans_eq (by rw [pow_add]; ring)

end Rectangles

end
end
end Complements
end
