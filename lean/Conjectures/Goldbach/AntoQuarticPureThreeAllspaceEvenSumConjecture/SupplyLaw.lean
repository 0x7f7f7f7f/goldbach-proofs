import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowLattice
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.FourierTools

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SupplyLaw, revision 2e79e8c715 (Apache-2.0).

section

/-! Independent sampling of two prime elements in specified real windows. -/

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic3.Semi
open Edge

def measure (N : ℕ) (A B : Finset Quad) (y : Grid N) : ℂ :=
  𝔼 a ∈ A, 𝔼 b ∈ B, if reduce N (prod a b) = y then (1:ℂ) else 0

def sample {α : Type*} (N : ℕ) (J : Finset α) (A B : α → Finset Quad)
    (y : Grid N) : ℂ := 𝔼 i ∈ J, measure N (A i) (B i) y

variable {N : ℕ} [NeZero N] {α : Type*}

theorem measure_sum (A B : Finset Quad) (f : Grid N → ℂ) :
    (∑ y, measure N A B y * f y) = 𝔼 a ∈ A, 𝔼 b ∈ B, f (reduce N (prod a b)) := by
  simp only [measure, expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp [ite_mul]

theorem wave_measure (A B : Finset Quad) (ξ : Freq N) :
    Fejer.wave (measure N A B) ξ = 𝔼 a ∈ A, 𝔼 b ∈ B, ξ (reduce N (prod a b)) :=
  measure_sum A B ξ

theorem sample_sum (J : Finset α) (A B : α → Finset Quad) (f : Grid N → ℂ) :
    (∑ y, sample N J A B y * f y) =
      𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i, f (reduce N (prod a b)) := by
  simp only [sample,expect_mul]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun i _ => measure_sum _ _ f

theorem wave_sample (J : Finset α) (A B : α → Finset Quad) (ξ : Freq N) :
    Fejer.wave (sample N J A B) ξ = 𝔼 i ∈ J, Fejer.wave (measure N (A i) (B i)) ξ := by
  simp only [sample,Fejer.wave,expect_mul]
  rw [expect_sum_comm]

end Quartic3.Semi

end
end

section

/-! Convexity for the restricted Fourier norm under independent sampling. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Semi
open Edge

variable {N : ℕ} [NeZero N] {α : Type*} {J : Finset α}

theorem jensen (hJ : J.Nonempty) (f : α → ℂ) :
    ‖𝔼 i ∈ J, f i‖^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
  let m := 𝔼 i ∈ J, ‖f i‖
  have h : m^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
    have h₁ := expect_le_expect (s:=J) (fun i _ =>
      show 2*m*‖f i‖-m^2 ≤ ‖f i‖^2 by nlinarith [sq_nonneg (‖f i‖-m)])
    rw [expect_sub_distrib, ← mul_expect, expect_const hJ] at h₁
    change 2*m*m-m^2 ≤ _ at h₁
    linarith only [h₁]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Fejer.norm_expect_le_avg J f) 2).trans h

theorem wave_sample_sub (hJ : J.Nonempty) (A B : α → Finset Quad) (ξ : Freq N) (z : ℂ) :
    ‖Fejer.wave (sample N J A B) ξ - z‖^2 ≤
      𝔼 i ∈ J, ‖Fejer.wave (measure N (A i) (B i)) ξ - z‖^2 := by
  rw [wave_sample]
  simpa only [expect_sub_distrib,expect_const hJ] using
    jensen hJ (fun i => Fejer.wave (measure N (A i) (B i)) ξ - z)

theorem wave_sample_bound (hJ : J.Nonempty) (A B : α → Finset Quad)
    (W : Finset (Freq N)) (f : Freq N → ℂ) {C : ℝ}
    (h : ∀ i ∈ J,
      (𝔼 ξ : Freq N, if ξ ∈ W then ‖Fejer.wave (measure N (A i) (B i)) ξ - f ξ‖^2
        else 0) ≤ C) :
    (𝔼 ξ : Freq N, if ξ ∈ W then ‖Fejer.wave (sample N J A B) ξ - f ξ‖^2
      else 0) ≤ C := by
  have hh := expect_le_expect h
  rw [expect_const hJ, expect_comm] at hh
  refine le_trans (expect_le_expect ?_) hh
  intro ξ _
  by_cases hξ : ξ ∈ W
  · simp only [ite_eq_left hξ]
    exact wave_sample_sub hJ A B ξ _
  simp only [ite_eq_right hξ,expect_const hJ, le_refl]

end Quartic3.Semi

end
end

section

/-! Counting mass and atom size for a product law with unique factor labels. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Quartic3.Semi
open Edge

variable {N : ℕ} {α : Type*} {J : Finset α} {A B : α → Finset Quad}
    {i : α} {a b : Quad} {y : Grid N}

theorem sample_hit (hy : sample N J A B y ≠ 0) :
    ∃ i ∈ J, ∃ a ∈ A i, ∃ b ∈ B i, reduce N (prod a b) = y := by
  unfold sample measure at hy
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_expect_ne_zero hy
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_expect_ne_zero h
  obtain ⟨b,hb,h⟩ := exists_ne_zero_of_expect_ne_zero h
  exact ⟨i,hi,a,ha,b,hb,by simpa using h⟩

theorem sample_atom (hi : i ∈ J) (ha : a ∈ A i) (hb : b ∈ B i)
    (hy : reduce N (prod a b) = y)
    (hu : ∀ j ∈ J, ∀ c ∈ A j, ∀ e ∈ B j,
      reduce N (prod c e) = y → i = j ∧ a = c ∧ b = e) :
    sample N J A B y = (((J.card : ℝ) * (A i).card * (B i).card)⁻¹ : ℝ) := by
  simp only [sample, measure, expect_eq_sum_div_card]
  rw [sum_eq_single_of_mem i hi]
  · rw [sum_eq_single_of_mem a ha]
    · rw [sum_eq_single_of_mem b hb]
      · simp only [hy,ite_true,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      intro e he hne
      exact ite_eq_right (fun h => hne (hu i hi a ha e he h).2.2.symm)
    intro c hc hne
    rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu i hi c hc e he h).2.1.symm))]
    exact zero_div _
  intro j hj hne
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun c hc => ?_))
  rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu j hj c hc e he h).1.symm))]
  exact zero_div _

theorem sample_re_norm (y : Grid N) :
    (sample N J A B y).re = ‖sample N J A B y‖ := by
  have h : sample N J A B y = ((𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i,
      if reduce N (prod a b) = y then (1:ℝ) else 0 : ℝ) : ℂ) := by
    simp only [sample, measure, expect_eq_sum_div_card,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast,apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [h,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg (expect_nonneg (fun _ _ => expect_nonneg
    (fun _ _ => expect_nonneg (fun _ _ => by split <;> norm_num))))).symm

theorem sample_total [NeZero N] (hJ : J.Nonempty) (h : ∀ i ∈ J,
    (A i).Nonempty ∧ (B i).Nonempty) :
    (∑ y, ‖sample N J A B y‖) = 1 ∧ (∑ y, (sample N J A B y).re) = 1 := by
  have h₁ : (∑ y, sample N J A B y) = 1 := by
    have h' := sample_sum (N:=N) J A B (fun _ => 1)
    simp only [mul_one] at h'
    rw [h',← expect_const hJ (1:ℂ)]
    apply expect_congr rfl
    intro i hi
    simp only [expect_const (h i hi).1, expect_const (h i hi).2, expect_const hJ]
  have h₂ : (∑ y, (sample N J A B y).re) = 1 := by
    rw [← Complex.re_sum,h₁,Complex.one_re]
  exact ⟨by simp_rw [← sample_re_norm]; exact h₂,h₂⟩

end Quartic3.Semi

end
end

section

/-! Integer logarithmic scales, residue labels, and the product distribution. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Quartic3.Semi
open Supply

def scales (T : ℕ) := Finset.Icc ⌈0.405*log T⌉₊ ⌊0.435*log T⌋₊

abbrev Index (M : Level) := ℕ × (Residue.Ring M)ˣ

def indices (M : Level) (T : ℕ) [Fintype (Residue.Ring M)] : Finset (Index M) :=
  scales T ×ˢ univ

def left {M : Level} (t d : ℝ) (i : Index M) : Finset Quad :=
  primes t (cube d) (exp i.1) M i.2.val

def right {M : Level} (t : ℝ) (Ω : Set Space) (T : ℕ) (x : Residue.Ring M)
    (i : Index M) : Finset Quad :=
  primes t Ω (T / exp i.1) M (x * (i.2⁻¹).val)

def law (N : ℕ) {M : Level} [Fintype (Residue.Ring M)] (t d : ℝ) (Ω : Set Space)
    (T : ℕ) (x : Residue.Ring M) : Edge.Grid N → ℂ :=
  sample N (indices M T) (left t d) (right t Ω T x)

structure Scales (T : ℕ) (A B : ℝ) : Prop where
  positive : 1 < T
  first : 0 < A
  second : 0 < B
  mul : A*B = T
  small_lo : (T:ℝ)^(0.405:ℝ) ≤ A
  small_hi : A ≤ (T:ℝ)^(0.435:ℝ)
  large_lo : (T:ℝ)^(0.565:ℝ) ≤ B
  large_hi : B ≤ (T:ℝ)^(0.595:ℝ)

variable {M : Level} {T : ℕ} {A B : ℝ}

theorem Scales.sizes (h : Scales T A B) :
    ((T:ℝ)^(0.4:ℝ) ≤ A ∧ A ≤ T) ∧ ((T:ℝ)^(0.4:ℝ) ≤ B ∧ B ≤ T) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast h.positive.le
  refine ⟨⟨le_trans ?_ h.small_lo,h.small_hi.trans ?_⟩,
    le_trans ?_ h.large_lo,h.large_hi.trans ?_⟩
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.435:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.595:ℝ) ≤ 1)).trans_eq
      (rpow_one _)

theorem scales_spec {j : ℕ} (ht : 1 < T) (hj : j ∈ scales T) :
    Scales T (exp j) (T / exp j) := by
  have ht' : 1 < (T:ℝ) := by exact_mod_cast ht
  have hT := zero_lt_one.trans ht'
  have hl := log_pos ht'
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hx := (Nat.ceil_le.mp h₁)
  have hy := (Nat.le_floor_iff (by positivity : 0 ≤ 0.435*log T)).mp h₂
  have h₃ : (T:ℝ)^(0.405:ℝ) ≤ exp j := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have h₄ : exp j ≤ (T:ℝ)^(0.435:ℝ) := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have hp := exp_pos (j:ℝ)
  refine ⟨ht,hp,div_pos hT hp,mul_div_cancel₀ _ hp.ne',h₃,h₄,?_,?_⟩
  · rw [le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (T:ℝ)^(0.565:ℝ))).trans_eq ?_
    rw [← rpow_add hT,show (0.565:ℝ)+0.435=1 by norm_num,rpow_one]
  rw [div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [← rpow_add hT,show (0.595:ℝ)+0.405=1 by norm_num,rpow_one]

theorem scales_card (hT : 100 ≤ log T) :
    log T / 50 ≤ ((scales T).card:ℝ) := by
  have hl : 0 ≤ log T := by linarith
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.405*log T)
  have h₂ := Nat.lt_floor_add_one (0.435*log T)
  have h₃ : ⌈0.405*log T⌉₊ ≤ ⌊0.435*log T⌋₊ + 1 := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_one]
    linarith
  rw [scales,Nat.card_Icc,Nat.cast_sub h₃,Nat.cast_add,Nat.cast_one]
  linarith

theorem scales_nonempty (hT : 100 ≤ log T) : (scales T).Nonempty := by
  rw [← card_pos,← Nat.cast_pos (α:=ℝ)]
  exact lt_of_lt_of_le (by linarith) (scales_card hT)

theorem scales_gap {i j : ℕ} (h : i < j) : 2 * exp i < exp j := by
  calc
    _ < exp 1 * exp i := mul_lt_mul_of_pos_right (by linarith [exp_one_gt_d9]) (exp_pos _)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      exact_mod_cast (show 1+i ≤ j by omega)

variable [Fintype (Residue.Ring M)]

theorem indices_nonempty (M : Level) [Fintype (Residue.Ring M)] (hT : 100 ≤ log T) :
    (indices M T).Nonempty :=
  (scales_nonempty hT).product univ_nonempty

theorem indices_card (M : Level) (T : ℕ) [Fintype (Residue.Ring M)] :
    (indices M T).card = (scales T).card * phiK M := by
  rw [indices,card_product,card_univ,phiK,Nat.card_eq_fintype_card]

theorem indices_spec (ht : 1 < T) {i : Index M} (hi : i ∈ indices M T) :
    Scales T (exp i.1) (T / exp i.1) := scales_spec ht (mem_product.mp hi).1

end Quartic3.Semi

end
end

section

/-! Geometric control of the physical product and the sizes of its factors. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Quartic3.Semi
open Supply

variable {t d A B : ℝ} {Ω : Set Space} {M : Level} {T : ℕ} {r s : Residue.Ring M} {a b : Quad}

theorem mem_body (ht : t^4 = 3) (hA : 0 < A) :
    A⁻¹ • emb t a ∈ body t ↔ ‖a‖ ≤ A := by
  have h : (A⁻¹ • coeff a ∈ Set.Icc (-1 : Space) 1) ↔ ‖A⁻¹ • coeff a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Set.mem_Icc,Pi.le_def,Pi.neg_apply, Pi.one_apply,Real.norm_eq_abs, abs_le]
    exact forall_and.symm
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),norm_coeff,inv_mul_le_iff₀ hA,mul_one] at h
  rw [body, ← realMap_coeff, ← map_smul, ← h]
  constructor
  · rintro ⟨x,hx,he⟩
    rwa [← realMap_injective ht he]
  exact fun hv => ⟨_,hv,rfl⟩

theorem product_inside (ht : t^4 = 3) (h : GoodWindow t d Ω) (hs : Scales T A B)
    (ha : a ∈ primes t (cube d) A M r) (hb : b ∈ primes t Ω B M s) :
    prod a b ∈ box4 T ∧ Residue.res M (prod a b) = r*s := by
  obtain ⟨ha,_,hr⟩ := (mem_primes ht (cube_bounded _) hs.first).mp ha
  obtain ⟨hb,_,hs'⟩ := (mem_primes ht h.bounded hs.second).mp hb
  refine ⟨box_mem.mpr ?_,by rw [Residue.res_mul,hr,hs']⟩
  have hh := h.inside _ ha _ hb
  rw [times_smul,← mul_inv,hs.mul,← emb_mul ht] at hh
  exact (mem_body ht (by exact_mod_cast (zero_lt_one.trans hs.positive))).mp hh


lemma small_coords (ht : t^4 = 3) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) :
    ∃ u : Space, (∀ i, 0 ≤ u i ∧ u i < d) ∧ emb t a = A • chart u := by
  have h := (mem_primes ht (cube_bounded _) hA).mp ha
  obtain ⟨u,hu,he⟩ := LogGrid.mem_cell.mp h.1
  rw [curve_ident] at he
  exact ⟨u,hu,by rw [he,smul_inv_smul₀ hA.ne']⟩

theorem small_shape (ht : t^4 = 3) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Fin 3) :
    A ≤ realPlaces t i a ∧ realPlaces t i a < exp d*A := by
  obtain ⟨u,hu,he⟩ := small_coords ht hA ha
  have h (j : Fin 4) : A ≤ A*exp (u j) ∧ A*exp (u j) < exp d*A :=
    ⟨le_mul_of_one_le_right hA.le (one_le_exp_iff.mpr (hu j).1),
      (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (hu j).2) hA).trans_eq (mul_comm ..)⟩
  have h₀ := h 0
  have h₁ := h 1
  rw [←chart0,← smul_eq_mul,← Pi.smul_apply,← he] at h₀
  rw [←chart1,← smul_eq_mul,← Pi.smul_apply,← he] at h₁
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₀

lemma arch_small (ht : t^4 = 3) (hA : 0 < A) (ha : a ∈ primes t (cube d) A M r)
    (i : Fin 3) : A ≤ ‖arch t i a‖ := by
  fin_cases i
  · change A ≤ ‖((ev t a:ℝ):ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (small_shape ht hA ha 0).1.trans (le_abs_self _)
  · change A ≤ ‖((ev (-t) a:ℝ):ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (small_shape ht hA ha 1).1.trans (le_abs_self _)
  · change A ≤ ‖zi (emb t a)‖
    obtain ⟨u,hu,he⟩ := small_coords ht hA ha
    rw [he,zi_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hA,zi_chart,Complex.norm_exp,zi_re]
    exact le_mul_of_one_le_right hA.le (one_le_exp_iff.mpr (hu 2).1)

theorem small_mass (ht : t^4 = 3) (hd : d ≤ chartRadius / 4) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) :
    A^4 ≤ mass a ∧ mass a < (2*A)^4 := by
  obtain ⟨u,hu,he⟩ := small_coords ht hA ha
  rw [mass_formula ht, he,size_smul hA.le, size,chart0,chart1,zi_chart,
    abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),Complex.norm_exp,zi_re]
  have hb (i) : 1 ≤ exp (u i) ∧ exp (u i) < 2 := by
    refine ⟨one_le_exp_iff.mpr (hu i).1,?_⟩
    have hh : u i < 1/2 := by linarith only [(hu i).2,hd,chartScale.small]
    exact (exp_lt_exp.mpr hh).trans_le
      ((exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans
        (by norm_num))
  constructor
  · exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hb 0).1 (hb 1).1)
        (one_le_pow₀ (hb 2).1))
  rw [mul_comm (2:ℝ) A,mul_pow,show (2:ℝ)^4=2*2*2^2 by norm_num]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul'' (mul_lt_mul'' (hb 0).2 (hb 1).2 (exp_pos _).le (exp_pos _).le)
      (pow_lt_pow_left₀ (hb 2).2 (exp_pos _).le (by decide)) (by positivity) (by positivity))
    (by positivity)

lemma zi_bound (x : Space) : ‖zi x‖ ≤ 2*‖x‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [zi_re,zi_im,two_mul,←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)

lemma size_bound (x : Space) : size x ≤ (2*‖x‖)^4 := by
  have h (i) : |x i| ≤ 2*‖x‖ := by
    rw [← Real.norm_eq_abs]
    linarith only [norm_nonneg x,norm_le_pi_norm x i]
  rw [size, pow_add (2*‖x‖) 2 2]
  exact mul_le_mul (by rw [sq]; exact mul_le_mul (h 0) (h 1) (abs_nonneg _) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) (zi_bound _) _) (by positivity) (by positivity)

lemma small_difference {c : Quad} (ht : t^4=3) (hd : d ≤ chartRadius/4) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (hc : c ∈ primes t (cube d) A M s) :
    mass (a-c) < mass a := by
  obtain ⟨u,hu,he⟩ := small_coords ht hA ha
  obtain ⟨v,hv,hf⟩ := small_coords ht hA hc
  have h₁ := LogGrid.rect_norm (LogGrid.mem_rect_zero.mpr hu)
  have h₂ := LogGrid.rect_norm (LogGrid.mem_rect_zero.mpr hv)
  have hr := chartScale.positive
  have hb := chart_lipschitz (x:=u) (y:=v) (by linarith) (by linarith)
  have hs : 2*‖chart u - chart v‖ < 1 := by
    linarith only [norm_sub_le u v,h₁,h₂,hb,hd,chartScale.small]
  rw [mass_formula ht,emb_sub,he,hf,← smul_sub,size_smul hA.le]
  refine lt_of_lt_of_le ?_ (small_mass ht hd hA ha).1
  exact mul_lt_of_lt_one_right (by positivity)
    ((size_bound _).trans_lt (pow_lt_one₀ (by positivity) hs (by decide)))

theorem large_mass (ht : t^4 = 3) (h : GoodWindow t d Ω) :
    ∃ q : ℝ, 0 < q ∧ ∀ (B : ℝ), 0 < B → ∀ b : Quad,
      B⁻¹ • emb t b ∈ Ω → q * B^4 ≤ mass b := by
  have hn : Ω.Nonempty := by
    by_contra! he
    have hv := h.volume_pos
    simp [vol,he] at hv
  obtain ⟨v,hv,hmin⟩ := h.bounded.isCompact_closure.exists_isMinOn
    (hn.mono subset_closure) size_cont.continuousOn
  refine ⟨size v,h.away v hv,?_⟩
  intro B hB b hb
  have h₁ : size v ≤ size (B⁻¹ • emb t b) := hmin (subset_closure hb)
  rw [size_smul (by positivity),inv_pow,←mass_formula ht] at h₁
  exact (mul_comm _ _).le.trans ((le_inv_mul_iff₀ (pow_pos hB 4)).mp h₁)

theorem mass_late (ht : t^4 = 3) (h : GoodWindow t d Ω) :
    ∀ᶠ T : ℕ in atTop, ∀ {A B : ℝ}, Scales T A B → ∀ {M : Level} {r s : Residue.Ring M}
      {a b : Quad}, a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
      (T:ℝ)^(1.60:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.76:ℝ) ∧
        (T:ℝ)^(2.24:ℝ) ≤ mass b := by
  obtain ⟨q,hq,hq'⟩ := large_mass ht h
  have hpow : Tendsto (fun T : ℕ => (T:ℝ)^(0.020:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.020)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 16,hpow.eventually_ge_atTop (1/q)]
    with T h₁ h₂ A B hs M r s a b ha hb
  have hT : 1 < (T:ℝ) := by exact_mod_cast hs.positive
  have hT' := zero_lt_one.trans hT
  obtain ⟨hl,hu⟩ := small_mass ht h.hd1 hs.first ha
  have hb' := hq' B hs.second b ((mem_primes ht h.bounded hs.second).mp hb).1
  refine ⟨le_trans ?_ hl,hu.le.trans ?_,le_trans ?_ hb'⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs.small_lo 4)
    rw [← rpow_mul_natCast hT'.le]
    exact rpow_le_rpow_of_exponent_le hT.le (by norm_num)
  · rw [mul_pow]
    refine (mul_le_mul (by exact (show (2:ℝ)^4 ≤ 16 by norm_num).trans h₁)
      (pow_le_pow_left₀ hs.first.le hs.small_hi 4) (by have := hs.first; positivity) (by positivity)).trans_eq ?_
    rw [← rpow_mul_natCast hT'.le, ← rpow_add hT']
    norm_num
  · have hh : (T:ℝ)^(2.24:ℝ) ≤ (T:ℝ)^(2.24:ℝ)*(q*(T:ℝ)^(0.020:ℝ)) :=
      le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hq).mp h₂)
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs.large_lo 4) hq.le))
    rw [mul_left_comm,← rpow_add hT',← rpow_mul_natCast hT'.le]
    norm_num

end Quartic3.Semi

end
end
