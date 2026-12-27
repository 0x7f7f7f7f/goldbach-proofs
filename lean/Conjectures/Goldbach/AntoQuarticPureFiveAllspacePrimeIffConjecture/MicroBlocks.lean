import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FourierTools
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MetricFacts
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from MicroBlocks in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Second-moment contraction on a finite circle. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset Quartic5.Fejer
open scoped Classical ComplexConjugate BigOperators

variable {ι : Type*} {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma phase_unit {Z : ℂ} (h : Z ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c*Z).re = ‖Z‖ := by
  refine ⟨conj Z / ‖Z‖, ?_, ?_⟩
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  rw [div_mul_eq_mul_div, mul_comm (conj Z) Z, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.ofReal_re]
  rw [sq,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

lemma half_line {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2.004) {z : ℂ} (hz : ‖z‖ = 1) :
    u*z.re ≤ 1.005 * (z.re + 0.71 + 0.36 * (z^2).re) := by
  have he : (z^2).re = 2*z.re^2-1 := by
    have hn := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,hz] at hn
    rw [sq z, Complex.mul_re]
    nlinarith only [hn]
  rw [he]
  by_cases h : 0 ≤ z.re
  · have ht := mul_le_mul_of_nonneg_right (show u ≤ 2.01 by linarith only [hu']) h
    nlinarith only [ht, sq_nonneg (36 * z.re - 25)]
  have ht := mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge h)
  nlinarith only [ht, sq_nonneg (36 * z.re + 25)]

lemma half_average (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hc : ∀ i ∈ s, p i * s.card ≤ 2.004)
    (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (h₁ : ‖∑ i ∈ s, z i‖ ≤ 0.001 * s.card)
    (h₂ : ‖∑ i ∈ s, z i ^ 2‖ ≤ 0.001 * s.card) :
    ‖∑ i ∈ s, (p i : ℂ) * z i‖ ≤ 0.72 := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simp [hs]
    norm_num
  by_cases h : (∑ i ∈ s, (p i : ℂ) * z i) = 0
  · rw [h,norm_zero]
    norm_num
  obtain ⟨a,ha,hz'⟩ := phase_unit h
  let f := fun i => a * z i
  have hr (i) (hi : i ∈ s) : ‖f i‖ = 1 := by simp [f,ha,hz i hi]
  have h1 : (∑ i ∈ s, (f i).re) ≤ 0.001 * s.card := by
    rw [← Complex.re_sum]
    apply (Complex.re_le_norm _).trans
    simp only [f,← mul_sum,norm_mul,ha,one_mul]
    exact h₁
  have h2 : (∑ i ∈ s, (f i^2).re) ≤ 0.001 * s.card := by
    rw [← Complex.re_sum]
    apply (Complex.re_le_norm _).trans
    simp only [f,mul_pow,← mul_sum,norm_mul,norm_pow,ha,one_pow,one_mul]
    exact h₂
  have he : ‖∑ i ∈ s, (p i : ℂ) * z i‖ = ∑ i ∈ s, p i * (f i).re := by
    rw [← hz',mul_sum,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [he]
  apply le_of_mul_le_mul_right _ (show 0 < (s.card:ℝ) by exact_mod_cast hs.card_pos)
  have ht := sum_le_sum (s:=s) (fun i hi =>
    half_line (mul_nonneg (hp i hi) (Nat.cast_nonneg _)) (hc i hi) (hr i hi))
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at ht
  simp_rw [mul_right_comm (p _) (s.card:ℝ)] at ht
  rw [← sum_mul] at ht
  linarith only [h1,h2,ht,Nat.cast_nonneg (α:=ℝ) s.card]

def pulse (a : Γ → ℝ) (ξ : AddChar Γ ℂ) : ℂ :=
  wave (fun x => (a x : ℂ)) ξ

lemma pulse_eq (a : Γ → ℝ) (ξ : AddChar Γ ℂ) :
    pulse a ξ = ∑ x, (a x : ℂ) * ξ x := rfl

lemma pulse_zero (a : Γ → ℝ) : pulse a 0 = (∑ x, a x : ℝ) := by
  simp [pulse,wave]

lemma pulse_norm (a : Γ → ℝ) (ha : ∀ x, 0 ≤ a x) (ξ : AddChar Γ ℂ) :
    ‖pulse a ξ‖ ≤ ∑ x, a x := by
  apply (norm_sum_le _ _).trans
  simp [Complex.norm_real,Real.norm_eq_abs,ha,abs_of_nonneg,AddChar.norm_apply]

lemma pulse_energy (a : Γ → ℝ) :
    ∑ ξ, ‖pulse a ξ‖^2 = Fintype.card Γ * ∑ x, a x ^ 2 := by
  have ht := wave_parseval (fun x => (a x : ℂ))
  rw [expect_eq_sum_div_card,card_univ,AddChar.card_eq,
    div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)] at ht
  simpa [pulse,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm] using ht

end Quartic5.LogGrid

end
end

section

/-! Convolution and the exceptional low modes on a finite additive group. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {a b d c : Γ → ℝ}

structure Law (p : Γ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def mix (a b : Γ → ℝ) (y : Γ) : ℝ := ∑ x, a x * b (y-x)

lemma mix_sum (a b f : Γ → ℝ) :
    (∑ y, mix a b y * f y) = ∑ x, a x * ∑ z, b z * f (x+z) := by
  simp only [mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => a x * (b (y-x)*f y))).symm.trans
    (by simp)

lemma mix_sumC (a b : Γ → ℝ) (f : Γ → ℂ) :
    (∑ y, (mix a b y : ℂ) * f y) =
      ∑ x, (a x : ℂ) * ∑ z, (b z : ℂ) * f (x+z) := by
  simp only [mix,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft x)
    (fun y => (a x : ℂ) * ((b (y-x) : ℂ)*f y))).symm.trans (by simp)

lemma Law.mix (ha : Law a) (hb : Law b) : Law (mix a b) := by
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (ha.nonneg _) (hb.nonneg _),?_⟩
  simpa [hb.total,ha.total] using mix_sum a b (fun _ => 1)

lemma pulse_mix (a b : Γ → ℝ) (ξ : AddChar Γ ℂ) :
    pulse (mix a b) ξ = pulse a ξ * pulse b ξ := by
  rw [pulse_eq,mix_sumC,pulse_eq,pulse_eq,sum_mul]
  simp only [mul_sum,AddChar.map_add_eq_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

lemma Law.at_zero (ha : Law a) : pulse a 0 = 1 := by rw [pulse_zero,ha.total]; norm_num

lemma Law.bounded (ha : Law a) (ξ : AddChar Γ ℂ) : ‖pulse a ξ‖ ≤ 1 :=
  (pulse_norm _ ha.nonneg ξ).trans ha.total.le

lemma Law.energy (ha : Law a) {K : ℝ} (h : ∀ y, a y * Fintype.card Γ ≤ K) :
    ∑ ξ, ‖pulse a ξ‖^2 ≤ K := by
  rw [pulse_energy,mul_sum]
  apply (sum_le_sum (s:=univ) (g := fun y => a y * K) fun y _ => ?_).trans
  · rw [← sum_mul,ha.total,one_mul]
  calc
    _ = a y * (a y * Fintype.card Γ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h y) (ha.nonneg y)

/-- A short probability kernel witnesses all the low modes at once. -/
lemma cost_point {A B C D : ℂ} (hA : ‖A‖ ≤ 1)
    (h : ‖A‖ ≤ 0.72 ∨ ‖B-C‖ ≤ 1 / 10^28 ∧ 1/2 ≤ ‖D‖) :
    ‖A * B‖^2 ≤ 0.52 * ‖B‖^2 + 2*‖C‖^2 + (1/10^54)*‖D‖^2 := by
  rw [norm_mul]
  rcases h with h|⟨h,hD⟩
  · have ht := pow_le_pow_left₀ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
      (mul_le_mul_of_nonneg_right h (norm_nonneg B)) 2
    linarith only [ht,sq_nonneg ‖B‖,sq_nonneg ‖C‖,sq_nonneg ‖D‖]
  · have hu := (mul_le_of_le_one_left (norm_nonneg B) hA).trans
      ((norm_le_norm_sub_add B C).trans (add_le_add_left h _))
    have ht := pow_le_pow_left₀ (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hu 2
    have hl := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) hD 2
    linarith only [ht,hl,sq_nonneg ‖B‖,sq_nonneg (‖C‖ - 1/10^28)]

lemma energy_estimate (ha : Law a) (hb : Law b) (hc : Law c)
    (hB : ∑ ξ, ‖pulse b ξ‖^2 ≤ 2.03) (hC : ∑ ξ, ‖pulse c ξ‖^2 ≤ 1.0121)
    (hD : ∑ ξ, ‖pulse d ξ‖^2 ≤ 10^49)
    (h : ∀ ξ, ‖pulse a ξ‖ ≤ 0.72 ∨
      ‖pulse b ξ-pulse c ξ‖ ≤ 1/10^28 ∧ 1/2 ≤ ‖pulse d ξ‖) :
    Fintype.card Γ * ∑ x, (mix a b x)^2 ≤ 1.56 := by
  have hp (ξ : AddChar Γ ℂ) :
      ‖pulse (mix a b) ξ‖^2 + (if ξ = 0 then (1.52 : ℝ) else 0) ≤
        0.52 * ‖pulse b ξ‖^2 + 2*‖pulse c ξ‖^2 + 1/10^54*‖pulse d ξ‖^2 := by
    rw [pulse_mix]
    split
    · subst ξ
      rw [ha.at_zero,hb.at_zero,hc.at_zero,one_mul,show ‖(1:ℂ)‖ = 1 by simp]
      linarith only [sq_nonneg ‖pulse d 0‖]
    rw [add_zero]
    exact cost_point (ha.bounded ξ) (h ξ)
  have ht := sum_le_sum (s:=univ) fun ξ _ => hp ξ
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true] at ht
  rw [← pulse_energy]
  linarith only [ht,hB,hC,hD]

end Quartic5.LogGrid

end
end

section

/-! Integer cells and their images in a four-dimensional cyclic group. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

abbrev Coord := Fin 4
abbrev Digits := Coord → ℕ
abbrev Point (n : ℕ) := Coord → ZMod n

def digits (m : ℕ) : Finset Digits := Fintype.piFinset fun _ => range m

def code (n : ℕ) (p : Digits) : Point n := fun i => (p i : ZMod n)

def region (n m : ℕ) : Finset (Point n) := (digits m).image (code n)

def axis (n : ℕ) (i : Coord) : Point n := Pi.single i 1

def uniform {Γ : Type*} (s : Finset Γ) (x : Γ) : ℝ :=
  if x ∈ s then (s.card : ℝ)⁻¹ else 0

variable {n m l : ℕ} {a : Digits} {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma mem_digits : a ∈ digits m ↔ ∀ i, a i < m := by
  simp [digits,Fintype.mem_piFinset]

lemma digits_card (m : ℕ) : (digits m).card = m^4 := by
  simp [digits,Fintype.card_piFinset]

lemma digits_mono (h : m ≤ l) : digits m ⊆ digits l :=
  fun _ ha => mem_digits.mpr fun i => (mem_digits.mp ha i).trans_le h

lemma code_zero (n : ℕ) : code n 0 = 0 := by ext; simp [code]
lemma code_add (n : ℕ) (a b : Digits) :
    code n (a+b) = code n a + code n b := by ext; simp [code]

omit [AddCommGroup Γ] [Fintype Γ] in
lemma uniform_ge (s : Finset Γ) (x : Γ) : 0 ≤ uniform s x := by
  unfold uniform
  split <;> positivity

omit [AddCommGroup Γ] in
lemma law_uniform {s : Finset Γ} (hs : s.Nonempty) : Law (uniform s) := by
  refine ⟨uniform_ge s,?_⟩
  rw [show (∑ x, uniform s x) = ∑ _x ∈ s, (s.card : ℝ)⁻¹ by
    simp [uniform]]
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')]

lemma uniform_pulse (s : Finset Γ) (ξ : AddChar Γ ℂ) :
    pulse (uniform s) ξ = 𝔼 x ∈ s, ξ x := by
  rw [pulse_eq]
  simp only [uniform,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,Complex.ofReal_inv,
    Complex.ofReal_natCast,expect_eq_sum_div_card,div_eq_inv_mul]

variable [NeZero n]

lemma points_card (n : ℕ) [NeZero n] : Fintype.card (Point n) = n^4 := by
  simp [Point,Coord,ZMod.card]

def digit (x : Point n) : Digits := fun i => (x i).val

lemma code_digit (x : Point n) : code n (digit x) = x := by
  ext
  simp [digit,code]

lemma digit_lt (x : Point n) : digit x ∈ digits n :=
  mem_digits.mpr fun _ => ZMod.val_lt _

omit [NeZero n] in
lemma digit_code (h : m ≤ n) (ha : a ∈ digits m) : digit (code n a) = a := by
  funext i
  exact ZMod.val_natCast_of_lt ((mem_digits.mp ha i).trans_le h)

omit [NeZero n] in
lemma code_inj (h : m ≤ n) : Set.InjOn (code n) ↑(digits m) := by
  intro x hx y hy he
  simpa [digit_code h (show x ∈ digits m from hx),digit_code h (show y ∈ digits m from hy)]
    using congrArg digit he

lemma mem_region (h : m ≤ n) {x : Point n} :
    x ∈ region n m ↔ digit x ∈ digits m := by
  rw [region,mem_image]
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ (digit_code h hy).symm ▸ hy,
    fun hx => ⟨digit x,hx,code_digit x⟩⟩

omit [NeZero n] in
lemma region_card (h : m ≤ n) : (region n m).card = m^4 := by
  rw [region,card_image_of_injOn (code_inj h),digits_card]

omit [NeZero n] in
lemma region_pos (h : 0 < m) : (region n m).Nonempty :=
  ⟨code n 0,mem_image_of_mem _ (mem_digits.mpr (fun _ => h))⟩

lemma axis_eval (n : ℕ) (i j : Coord) :
    axis n i j = if i = j then 1 else 0 := by simp [axis,Pi.single_apply,eq_comm]

lemma code_sum (n : ℕ) (a : Digits) : code n a = ∑ i, a i • axis n i := by
  funext j
  simp [code,Finset.sum_apply,axis_eval]

omit [NeZero n] in
lemma char_nsmul (ξ : AddChar (Point n) ℂ) (x : Point n) (k : ℕ) :
    ξ (k • x) = ξ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,AddChar.map_add_eq_mul,ih,pow_succ]

omit [NeZero n] in
lemma char_code (ξ : AddChar (Point n) ℂ) (a : Digits) :
    ξ (code n a) = ∏ i, ξ (axis n i) ^ a i := by
  rw [code_sum]
  induction (univ : Finset Coord) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,char_nsmul,ih]

omit [NeZero n] in
lemma region_wave (h : m ≤ n) (ξ : AddChar (Point n) ℂ) :
    (∑ x ∈ region n m, ξ x) = ∏ i, ∑ j ∈ range m, ξ (axis n i) ^ j := by
  rw [region,sum_image (code_inj h)]
  simp_rw [char_code]
  exact (prod_univ_sum (fun _ : Coord => range m) (fun i j => ξ (axis n i) ^ j)).symm

end Quartic5.LogGrid

end
end

section

/-! A single random bit on each axis deals with characters close to order two. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

variable {m n : ℕ} [NeZero n] {a : Point n → ℝ}

lemma geom_trivial (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ j ∈ range m, z^j‖ ≤ (m:ℝ) :=
  (norm_sum_le _ _).trans (by simp [norm_pow,hz])

lemma geom_small (z : ℂ) (hz : ‖z‖ = 1) (hm : 2000 ≤ m * ‖z-1‖) :
    ‖∑ j ∈ range m, z^j‖ ≤ 0.001 * m := by
  have hp : 0 < ‖z-1‖ := by
    by_contra! ht
    linarith only [hm,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) m) ht]
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_mul,geom_sum_mul]
  have h := norm_sub_le (z^m) 1
  rw [norm_pow,hz,one_pow,show ‖(1:ℂ)‖ = 1 by simp] at h
  linarith only [hm,h]

lemma region_estimate (h : m ≤ n) (ξ : AddChar (Point n) ℂ) (i : Coord)
    {x : ℝ} (hx : ‖∑ j ∈ range m, ξ (axis n i) ^ j‖ ≤ x * m) :
    ‖∑ y ∈ region n m, ξ y‖ ≤ x * (region n m).card := by
  rw [region_wave h,Quartic5.metric_prod,region_card h,← mul_prod_erase _ _ (mem_univ i)]
  have he : (univ.erase i).card = 3 := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    rfl
  apply (mul_le_mul hx (prod_le_prod₀
    (fun k _ => norm_nonneg (∑ j ∈ range m, ξ (axis n k)^j))
    (fun k _ => geom_trivial _ (AddChar.norm_apply ξ (axis n k)) m))
    (by positivity) ((norm_nonneg _).trans hx)).trans
  rw [prod_const,he,Nat.cast_pow]
  exact le_of_eq (by ring)

lemma dither_bound (h : 2 ≤ n) (ξ : AddChar (Point n) ℂ) (i : Coord)
    (hbad : ‖ξ (axis n i) + 1‖ ≤ 1.44) :
    ‖pulse (uniform (region n 2)) ξ‖ ≤ 0.72 := by
  rw [uniform_pulse,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  have hp : 0 < ((region n 2).card:ℝ) :=
    by exact_mod_cast (region_pos (n:=n) (by decide : 0 < 2)).card_pos
  rw [div_le_iff₀ hp]
  apply region_estimate h ξ i
  rw [sum_range_succ,sum_range_one,pow_zero,pow_one,add_comm]
  norm_num at hbad ⊢
  exact hbad

def Capped (n m : ℕ) [NeZero n] (a : Point n → ℝ) : Prop :=
  Law a ∧ (∀ x, x ∉ region n m → a x = 0) ∧ (∀ x, a x * (m:ℝ)^4 ≤ 2.004)

lemma high_bound (h : m ≤ n) (hn : 2 ≤ n) (ha : Capped n m a)
    (ξ : AddChar (Point n) ℂ) (i : Coord) (hi : 2000 ≤ m * ‖ξ (axis n i)-1‖) :
    ‖pulse (mix (uniform (region n 2)) a) ξ‖ ≤ 0.72 := by
  rw [pulse_mix,norm_mul]
  by_cases hbad : ‖ξ (axis n i)+1‖ ≤ 1.44
  · exact (mul_le_of_le_one_right (norm_nonneg _) (ha.1.bounded _)).trans
      (dither_bound hn ξ i hbad)
  have ht : 2000 ≤ m * ‖(ξ+ξ) (axis n i)-1‖ := by
    rw [AddChar.add_apply,← sq,show (ξ (axis n i))^2-1 =
      (ξ (axis n i)+1)*(ξ (axis n i)-1) by ring,norm_mul,mul_left_comm]
    exact hi.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hbad]))
  have hb := (law_uniform (region_pos (n:=n) (by decide : 0 < 2))).bounded ξ
  apply (mul_le_of_le_one_left (norm_nonneg _) hb).trans
  rw [pulse_eq,← sum_subset (subset_univ (region n m)) (by
    intro y _ hy
    simp [ha.2.1 y hy])]
  apply half_average _ _ _ (fun y _ => ha.1.nonneg y)
  · intro y _
    rw [region_card h,Nat.cast_pow]
    exact ha.2.2 y
  · exact fun y _ => AddChar.norm_apply _ _
  · exact region_estimate h ξ i (geom_small _ (AddChar.norm_apply _ _) hi)
  have h₂ := region_estimate h (ξ+ξ) i (geom_small _ (AddChar.norm_apply _ _) ht)
  simpa only [AddChar.add_apply,sq] using h₂

end Quartic5.LogGrid

end
end

section

/-! Low characters vary little on small cubes. One test kernel bounds
their total number using Parseval. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {m n k : ℕ} [NeZero n]

lemma char_triangle (ξ : AddChar Γ ℂ) (x y : Γ) :
    ‖ξ (x+y)-1‖ ≤ ‖ξ x-1‖ + ‖ξ y-1‖ := by
  rw [AddChar.map_add_eq_mul,
    show ξ x*ξ y-1=(ξ x-1)+(ξ y-1)*ξ x by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,AddChar.norm_apply,mul_one]

lemma char_step (ξ : AddChar Γ ℂ) (x : Γ) (j : ℕ) :
    ‖ξ (j • x)-1‖ ≤ j*‖ξ x-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (char_triangle ξ _ _).trans (add_le_add_left ih _)

lemma char_stack {I : Type*} (ξ : AddChar Γ ℂ) (s : Finset I) (v : I → Γ) :
    ‖ξ (∑ i ∈ s, v i) - 1‖ ≤ ∑ i ∈ s, ‖ξ (v i)-1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (char_triangle ξ _ _).trans (add_le_add_right ih _)

def Slow (m : ℕ) (ξ : AddChar (Point n) ℂ) : Prop :=
  ∀ i, m * ‖ξ (axis n i)-1‖ ≤ 2000

lemma Slow.travel {ξ : AddChar (Point n) ℂ} (h : Slow m ξ)
    {p : Digits} (hp : p ∈ digits k) :
    m * ‖ξ (code n p)-1‖ ≤ 12000 * k := by
  rw [code_sum]
  apply (mul_le_mul_of_nonneg_left (char_stack ξ _ _) (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  apply (sum_le_sum (s:=univ) (g:=fun _ : Coord => (k:ℝ)*2000) fun i _ => ?_).trans
  · simp [Coord]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  apply (mul_le_mul_of_nonneg_left (char_step ξ _ _) (Nat.cast_nonneg m)).trans
  rw [mul_left_comm]
  exact mul_le_mul (by exact_mod_cast (mem_digits.mp hp i).le) (h i) (by positivity)
    (Nat.cast_nonneg _)

lemma pulse_near {a : Γ → ℝ} (ha : Law a) (ξ : AddChar Γ ℂ) (δ : ℝ)
    (h : ∀ x, a x ≠ 0 → ‖ξ x - 1‖ ≤ δ) : ‖pulse a ξ - 1‖ ≤ δ := by
  have he : (∑ x, (a x : ℂ)) = 1 := by exact_mod_cast ha.total
  rw [pulse_eq,← he,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun x => a x * δ) fun x _ => ?_).trans
  · rw [← sum_mul,ha.total,one_mul]
  by_cases hx : a x = 0
  · simp [hx]
  rw [show (a x:ℂ)*ξ x-a x=(a x:ℂ)*(ξ x-1) by ring,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (ha.nonneg _)]
  exact mul_le_mul_of_nonneg_left (h x hx) (ha.nonneg _)

lemma slow_test (hm : 0 < m) (hn : n = 1002*m) (hdiv : 100000 ∣ m)
    {ξ : AddChar (Point n) ℂ} (h : Slow m ξ) :
    1/2 ≤ ‖pulse (uniform (region n (m/100000))) ξ‖ := by
  have hk : 0 < m/100000 :=
    Nat.div_pos (Nat.le_of_dvd hm hdiv) (by decide)
  have hs : m/100000 ≤ n := by omega
  have hl : (m/100000:ℕ)*100000 ≤ m := Nat.div_mul_le_self _ _
  have hr : (((m/100000:ℕ):ℝ))*100000 ≤ m := by exact_mod_cast hl
  have ha : Law (uniform (region n (m/100000))) := law_uniform (region_pos hk)
  have ht := pulse_near ha ξ (1/2) (by
    intro x hx
    have hx' : x ∈ region n (m/100000) := by
      by_contra he
      simp [uniform,he] at hx
    have hu := h.travel ((mem_region hs).mp hx')
    rw [code_digit] at hu
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by exact_mod_cast hm)
    linarith only [hr,hu,Nat.cast_nonneg (α:=ℝ) (m/100000)])
  have hu := norm_sub_norm_le (1:ℂ) (pulse (uniform (region n (m/100000))) ξ)
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at hu
  linarith only [ht,hu]

lemma test_mass (hm : 0 < m) (hn : n = 1002*m) (hdiv : 100000 ∣ m) :
    ∑ ξ, ‖pulse (uniform (region n (m/100000))) ξ‖^2 ≤ 10^49 := by
  have hk : 0 < m/100000 := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by decide)
  have hs : m/100000 ≤ n := by omega
  apply (law_uniform (region_pos (n:=n) hk)).energy
  intro x
  rw [uniform,points_card,region_card hs]
  split
  · rw [inv_mul_le_iff₀ (by positivity)]
    have he : n = 1002 * (100000 * (m / 100000)) := by
      rw [Nat.mul_div_cancel' hdiv,hn]
    have he' : (n:ℝ) = 1002 * (100000 * ((m/100000:ℕ):ℝ)) := by exact_mod_cast he
    rw [Nat.cast_pow,Nat.cast_pow,he']
    linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) (m/100000)) 4]
  · rw [zero_mul]
    positivity

end Quartic5.LogGrid

end
end

section

/-! Subdivision of integer cells into a fixed number of larger blocks. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

def first (k : ℕ) (u : Digits) : Digits := fun i => k*u i

variable {n m k l : ℕ}

lemma first_add {p q : Digits} (hp : p ∈ digits l) (hq : q ∈ digits k) :
    first k p + q ∈ digits (l*k) := by
  apply mem_digits.mpr
  intro i
  have h₁ := Nat.mul_le_mul_left k (show p i + 1 ≤ l from mem_digits.mp hp i)
  rw [mul_add,mul_one,mul_comm k l] at h₁
  exact lt_of_lt_of_le (Nat.add_lt_add_left (mem_digits.mp hq i) _) h₁

lemma split_digits (hk : 0 < k) {R : Type*} [AddCommMonoid R] (f : Digits → R) :
    (∑ p ∈ digits (l*k), f p) =
      ∑ u ∈ digits l, ∑ v ∈ digits k, f (first k u + v) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => first k p.1 + p.2)
    (fun p _ => (fun i => p i / k, fun i => p i % k)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact first_add (mem_product.mp hp).1 (mem_product.mp hp).2
  · intro p hp
    refine mem_product.mpr ⟨mem_digits.mpr fun i => ?_,
      mem_digits.mpr fun i => Nat.mod_lt _ hk⟩
    exact (Nat.div_lt_iff_lt_mul hk).mpr (mem_digits.mp hp i)
  · intro p hp
    have hq := mem_digits.mp (mem_product.mp hp).2
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (k*p.1 i + p.2 i)/k = _
      rw [add_comm,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt (hq i),zero_add]
    change (k*p.1 i + p.2 i) % k = _
    rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hq i)]
  · intro p _
    exact funext fun i => Nat.div_add_mod (p i) k

def block (n k : ℕ) (b : Point n → ℝ) (u : Digits) : ℝ :=
  ∑ v ∈ digits k, b (code n (first k u + v))

variable [NeZero n] {b : Point n → ℝ}

omit [NeZero n] in
lemma region_sum (h : m ≤ n) {R : Type*} [AddCommMonoid R] (f : Point n → R) :
    (∑ p ∈ region n m, f p) = ∑ u ∈ digits m, f (code n u) := by
  rw [region,sum_image (code_inj h)]

lemma Capped.split (h : Capped n (l*k) b) (hk : 0 < k) (hn : l*k ≤ n)
    {R : Type*} [AddCommMonoid R] (f : Point n → R)
    (hf : ∀ x, b x = 0 → f x = 0) :
    ∑ x, f x =
      ∑ u ∈ digits l, ∑ v ∈ digits k, f (code n (first k u + v)) := by
  rw [← split_digits hk (fun p => f (code n p)),← region_sum hn]
  exact (sum_subset (subset_univ _) (fun x _ hx => hf x (h.2.1 x hx))).symm

lemma Capped.block_total (h : Capped n (l*k) b) (hk : 0 < k) (hn : l*k ≤ n) :
    (∑ u ∈ digits l, block n k b u) = 1 :=
  (h.split hk hn b (fun _ e => e)).symm.trans h.1.total

lemma cap_uniform (h : 0 < m) (hn : m ≤ n) :
    Capped n m (uniform (region n m)) := by
  refine ⟨law_uniform (region_pos h),fun x hx => by simp [uniform,hx],?_⟩
  intro x
  rw [uniform,region_card hn,Nat.cast_pow]
  split
  · rw [inv_mul_cancel₀ (by positivity)]
    norm_num
  norm_num

omit [NeZero n] in
lemma block_uniform (hl : 0 < l) (hk : 0 < k) (hn : l*k ≤ n) {u : Digits}
    (hu : u ∈ digits l) :
    block n k (uniform (region n (l*k))) u = ((l:ℝ)^4)⁻¹ := by
  have he (v) (hv : v ∈ digits k) :
      uniform (region n (l*k)) (code n (first k u+v)) = (((l:ℝ)*k)^4)⁻¹ := by
    have ht : code n (first k u+v) ∈ region n (l*k) :=
      mem_image_of_mem (code n) (first_add hu hv)
    simp only [uniform,ht,ite_true,region_card hn,Nat.cast_pow,Nat.cast_mul]
  rw [block,sum_congr rfl he,sum_const,digits_card,nsmul_eq_mul,Nat.cast_pow]
  field_simp


end Quartic5.LogGrid

end
end

section

/-! Uniformity on a fixed subdivision controls every slowly varying character. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

variable {n m k l : ℕ} [NeZero n] {b : Point n → ℝ} {ξ : AddChar (Point n) ℂ}

def Flat (n l k : ℕ) [NeZero n] (b : Point n → ℝ) : Prop :=
  ∀ u ∈ digits l, block n k b u * (l:ℝ)^4 ≤ 1 + 1/10^30

def rough (l k : ℕ) (b : Point n → ℝ) (ξ : AddChar (Point n) ℂ) :=
  ∑ u ∈ digits l, (block n k b u : ℂ) * ξ (code n (first k u))

lemma Slow.small (h : Slow m ξ) (hk : 0 < k) (hm : m = 10^36*k)
    {v : Digits} (hv : v ∈ digits k) :
    ‖ξ (code n v)-1‖ ≤ 1/10^30 := by
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by rw [hm]; positivity)
  refine (h.travel hv).trans ?_
  rw [hm,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

lemma Slow.approx (h : Slow m ξ) (hk : 0 < k) (hm : m = 10^36*k)
    (hn : l*k ≤ n) (hb : Capped n (l*k) b) :
    ‖pulse b ξ - rough l k b ξ‖ ≤ 1/10^30 := by
  rw [pulse_eq,hb.split hk hn (fun x => (b x : ℂ)*ξ x) (by intro x hx; simp [hx]),
    LogGrid.rough, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g:=fun u => block n k b u*(1/10^30)) fun u _ => ?_).trans ?_
  · simp only [block,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun v hv => ?_
    rw [← mul_sub,code_add,AddChar.map_add_eq_mul,← mul_sub_one,norm_mul,norm_mul,
      AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.1.nonneg _)]
    exact mul_le_mul_of_nonneg_left (h.small hk hm hv) (hb.1.nonneg _)
  rw [← sum_mul,hb.block_total hk hn,one_mul]

lemma Flat.compare (hf : Flat n l k b) (hk : 0 < k) (hl : 0 < l)
    (hn : l*k ≤ n) (hb : Capped n (l*k) b) (ξ : AddChar (Point n) ℂ) :
    ‖rough l k b ξ - rough l k (uniform (region n (l*k))) ξ‖ ≤ 2/10^30 := by
  let u := uniform (region n (l*k))
  have hu : Capped n (l*k) u := cap_uniform (Nat.mul_pos hl hk) hn
  rw [rough,rough,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g:=fun p =>
      (1+2/10^30) * block n k u p - block n k b p) fun p hp => ?_).trans ?_
  · rw [← sub_mul,norm_mul,AddChar.norm_apply,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hv : block n k u p = ((l:ℝ)^4)⁻¹ := block_uniform hl hk hn hp
    change |block n k b p - block n k u p| ≤ _
    rw [hv]
    have hh : block n k b p ≤ (1+1/10^30)*((l:ℝ)^4)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact hf p hp
    have hnn : 0 ≤ ((l:ℝ)^4)⁻¹ := by positivity
    exact abs_le.mpr ⟨by linarith only [hnn],by linarith only [hh]⟩
  rw [sum_sub_distrib,← mul_sum,hu.block_total hk hn,hb.block_total hk hn]
  exact le_of_eq (by ring)

lemma Slow.flat (h : Slow m ξ) (hk : 0 < k) (hm : m = 10^36*k) (hl : 0 < l)
    (hn : l*k ≤ n) (hb : Capped n (l*k) b) (hf : Flat n l k b) :
    ‖pulse b ξ-pulse (uniform (region n (l*k))) ξ‖ ≤ 1/10^28 := by
  have hu := cap_uniform (Nat.mul_pos hl hk) hn
  have h₁ := h.approx hk hm hn hb
  have h₂ := h.approx hk hm hn hu
  have h₃ := hf.compare hk hl hn hb ξ
  rw [norm_sub_rev] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub _ (rough l k b ξ) _).trans
  apply (add_le_add h₁ (norm_sub_le_norm_sub_add_norm_sub _
    (rough l k (uniform (region n (l*k))) ξ) _)).trans
  linarith only [h₂,h₃]

end Quartic5.LogGrid

end
end

section

/-! A discrete variance estimate independent of the resolution of the grid. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

variable {n m k : ℕ} [NeZero n] {a b : Point n → ℝ}

def jitter (a b : Point n → ℝ) : Point n → ℝ :=
  mix (mix (uniform (region n 2)) a) b

lemma law_jitter (ha : Law a) (hb : Law b) : Law (jitter a b) :=
  ((law_uniform (region_pos (by decide : 0 < 2))).mix ha).mix hb

lemma cap_bound (hn : n = 1002*m) (hb : Capped n (1000*m) b) :
    ∑ ξ, ‖pulse b ξ‖^2 ≤ 2.03 := by
  apply hb.1.energy
  intro y
  have hy := hb.2.2 y
  rw [points_card,Nat.cast_pow,
    show (n:ℝ) = 1002*m by exact_mod_cast hn]
  push_cast at hy
  linarith only [hy]

lemma ref_bound (hn : n = 1002*m) (hm : 0 < m) :
    ∑ ξ, ‖pulse (uniform (region n (1000*m))) ξ‖^2 ≤ 1.0121 := by
  have h := cap_uniform (n:=n) (m:=1000*m) (by omega) (by omega)
  apply h.1.energy
  intro y
  rw [uniform,region_card (by omega : 1000*m ≤ n),points_card,Nat.cast_pow,Nat.cast_pow,
    show (n:ℝ) = 1002*m by exact_mod_cast hn]
  split
  · rw [inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 4]
  · rw [zero_mul]
    norm_num

def sections : ℕ := 10^36

theorem contract (hk : 0 < k) (hm : m = sections*k) (hn : n = 1002*m)
    (ha : Capped n m a) (hb : Capped n (1000*m) b)
    (hf : Flat n (1000*sections) k b) :
    (n:ℝ)^4 * ∑ x, (jitter a b x)^2 ≤ 1.56 := by
  have hpos : 0 < m := by rw [hm]; exact Nat.mul_pos (by decide) hk
  have hd : 100000 ∣ m := by rw [hm]; exact dvd_mul_of_dvd_left (by decide) _
  have hcard : (Fintype.card (Point n):ℝ) = (n:ℝ)^4 := by
    rw [points_card,Nat.cast_pow]
  rw [← hcard]
  have hu := cap_uniform (n:=n) (m:=1000*m) (by omega) (by omega)
  refine energy_estimate
    ((law_uniform (region_pos (by decide : 0 < 2))).mix ha.1) hb.1 hu.1
    (cap_bound hn hb) (ref_bound hn hpos) (test_mass hpos hn hd) ?_
  intro ξ
  by_cases hs : Slow m ξ
  · refine Or.inr ⟨?_,slow_test hpos hn hd hs⟩
    have he : 1000*m = (1000*sections)*k := by rw [hm,mul_assoc]
    rw [he] at hb ⊢
    exact hs.flat hk hm (by decide) (he ▸ (show 1000*m ≤ n by omega)) hb hf
  unfold Slow at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  exact Or.inl (high_bound (by omega) (by omega) ha ξ i hi.le)

end Quartic5.LogGrid

end
end

section

/-! The mesh is fixed independently of the radius of the major arcs. -/

noncomputable section
namespace Quartic5.LogGrid
open Real Filter
open scoped Classical BigOperators Topology

def depth (T : ℕ) : ℕ := 1 + ⌊(T:ℝ)^(0.000001:ℝ)⌋₊
def mesh (T : ℕ) := sections * depth T
def radix (T : ℕ) := 1002 * mesh T
def step (T : ℕ) (r : ℝ) : ℝ := r / mesh T

lemma depth_pos (T : ℕ) : 0 < depth T := Nat.add_pos_left one_pos _
lemma mesh_pos (T : ℕ) : 0 < mesh T := Nat.mul_pos (by decide) (depth_pos T)
lemma radix_pos (T : ℕ) : 0 < radix T := Nat.mul_pos (by decide) (mesh_pos T)
lemma step_pos (T : ℕ) {r : ℝ} (hr : 0 < r) : 0 < step T r :=
  div_pos hr (by exact_mod_cast mesh_pos T)
lemma step_mul (T : ℕ) (r : ℝ) : mesh T * step T r = r :=
  mul_div_cancel₀ _ (by exact_mod_cast (mesh_pos T).ne')

lemma step_scale (T l : ℕ) (r : ℝ) : ((l * mesh T : ℕ):ℝ)*step T r = l*r := by
  rw [Nat.cast_mul,mul_assoc,step_mul]

lemma step_macro (T l : ℕ) (hl : 0 < l) (r : ℝ) :
    depth T * step T r = ((l:ℝ)*r) / ((l * sections:ℕ):ℝ) := by
  rw [eq_div_iff (by exact_mod_cast (Nat.mul_pos hl (show 0 < sections by decide)).ne'),
    Nat.cast_mul,mul_comm, mul_assoc, ← mul_assoc (sections:ℝ), ← Nat.cast_mul]
  exact congrArg ((l:ℝ)*·) (step_mul T r)

lemma step_bound (T : ℕ) {r : ℝ} (hr : 0 ≤ r) : step T r ≤ r :=
  div_le_self hr (by exact_mod_cast (mesh_pos T))

lemma large_from_power {a : ℝ} (ha : 0 < a) {P : ℝ → Prop} (h : ∀ᶠ y in atTop, P y) :
    ∀ᶠ T : ℕ in atTop, ∀ y : ℝ, (T:ℝ)^a ≤ y → P y := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  filter_upwards [((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop b)] with T hT
  exact fun y hy => hb _ (hT.trans hy)

lemma power_absorb (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ T : ℕ in atTop, C * (T:ℝ)^a ≤ (T:ℝ)^b := by
  filter_upwards [eventually_gt_atTop (0:ℕ),((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop C)] with T hT hC
  have ht : 0 < (T:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_right (show C ≤ (T:ℝ)^(b-a) from hC) (by positivity)).trans ?_
  rw [← rpow_add ht,sub_add_cancel]

lemma mesh_lower (T : ℕ) : (T:ℝ)^(0.000001:ℝ) ≤ mesh T := by
  have h : (T:ℝ)^(0.000001:ℝ) < depth T := by
    rw [depth,Nat.cast_add,Nat.cast_one,add_comm]
    exact Nat.lt_floor_add_one _
  exact h.le.trans (by exact_mod_cast
    (Nat.le_mul_of_pos_left (depth T) (show 0 < sections by decide)))

lemma mesh_upper : ∀ᶠ T : ℕ in atTop, (mesh T:ℝ) ≤ (T:ℝ)^(0.000002:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),power_absorb ((sections:ℝ)*2)
    (by norm_num : (0.000001:ℝ) < 0.000002)] with T hT h
  have h1 := one_le_rpow (show (1:ℝ) ≤ T by exact_mod_cast hT)
    (by norm_num : (0:ℝ) ≤ 0.000001)
  rw [mesh,Nat.cast_mul]
  refine le_trans ?_ h
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [depth,Nat.cast_add,Nat.cast_one]
  linarith only [h1,Nat.floor_le (by positivity : 0 ≤ (T:ℝ)^(0.000001:ℝ))]

lemma mesh_cube (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ T : ℕ in atTop, C*(radix T:ℝ)^4 ≤ T := by
  filter_upwards [mesh_upper,power_absorb (C*1002^4)
    (by norm_num : (0.000002:ℝ)*(↑(4:ℕ):ℝ) < 1)] with T hT h
  rw [rpow_mul_natCast (by positivity),rpow_one] at h
  rw [radix,Nat.cast_mul,Nat.cast_ofNat,mul_pow,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 4)
    (by positivity)).trans h

lemma step_short {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      Y^(-0.00001:ℝ) ≤ c*step T r := by
  filter_upwards [eventually_gt_atTop (0:ℕ),mesh_upper,power_absorb (c*r)⁻¹
    (by norm_num : (0.000002:ℝ) < 0.4*0.00001)] with T hT hM h
  intro Y hY
  have hy := lt_of_lt_of_le (by positivity) hY
  have hm : 0 < (mesh T:ℝ) := by exact_mod_cast mesh_pos T
  rw [rpow_mul (by positivity)] at h
  have hu := h.trans (rpow_le_rpow (by positivity) hY (by norm_num))
  rw [inv_mul_le_iff₀ (by positivity)] at hu
  rw [rpow_neg hy.le,step,← mul_div_assoc,inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ hm,one_mul]
  exact hM.trans hu

lemma step_major {b : ℝ} (hb : b ≤ 0.0000001) (r C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, C*((T:ℝ)^b)^4 * ((T:ℝ)^b*step T r)^2 ≤ ε := by
  filter_upwards [power_absorb (C*r^2/ε) (by push_cast; linarith only [hb] :
    b*(↑(4:ℕ):ℝ)+b*(↑(2:ℕ):ℝ) < (0.000001:ℝ)*(↑(2:ℕ):ℝ)),
    eventually_gt_atTop (0:ℕ)] with T h hT
  rw [rpow_add (by positivity),rpow_mul_natCast (by positivity),
    rpow_mul_natCast (by positivity),rpow_mul_natCast (by positivity)] at h
  have hu := h.trans (pow_le_pow_left₀ (by positivity) (mesh_lower T) 2)
  have hm : 0 < (mesh T:ℝ) := by exact_mod_cast mesh_pos T
  rw [step,← mul_div_assoc,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hu
  linarith only [hu]

end Quartic5.LogGrid

end
end

section

/-! Exact weighted sums over a partition and histograms on a finite cube. -/

noncomputable section
namespace Quartic5.LogGrid
open Finset
open scoped Classical BigOperators

variable {ι α : Type*} {I : Finset ι} {F : ι → Finset α} {S : Finset α}

structure Parts (I : Finset ι) (F : ι → Finset α) (S : Finset α) : Prop where
  mem : ∀ x, x ∈ S ↔ ∃ i ∈ I, x ∈ F i
  unique : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ F i, x ∈ F j → i = j

lemma Parts.sum (h : Parts I F S) {R : Type*} [AddCommMonoid R] (f : α → R) :
    ∑ x ∈ S, f x = ∑ i ∈ I, ∑ x ∈ F i, f x := by
  have he : S = I.biUnion F := ext fun x => (h.mem x).trans mem_biUnion.symm
  rw [he,sum_biUnion]
  exact fun i hi j hj ne => disjoint_left.mpr fun x hx hy => ne (h.unique i hi j hj x hx hy)

lemma Parts.count (h : Parts I F S) : (S.card : ℝ) = ∑ i ∈ I, ((F i).card : ℝ) := by
  simpa using h.sum fun _ => (1 : ℝ)

def weight (S U : Finset α) : ℝ := U.card / (S.card : ℝ)

lemma weight_nn (S U : Finset α) : 0 ≤ weight S U := by unfold weight; positivity

lemma Parts.unit (h : Parts I F S) (hp : S.Nonempty) :
    ∑ i ∈ I, weight S (F i) = 1 := by
  unfold weight
  rw [← sum_div,← h.count,div_self (by exact_mod_cast hp.card_pos.ne')]

lemma Parts.avg (h : Parts I F S) (f : α → ℂ) :
    (𝔼 x ∈ S, f x) = ∑ i ∈ I, (weight S (F i):ℂ) * (𝔼 x ∈ F i, f x) := by
  rw [expect_eq_sum_div_card,h.sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_eq_sum_div_card,weight,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  by_cases hf : F i = ∅
  · simp [hf]
  have ht : ((F i).card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hf)).ne'
  rw [div_mul_div_comm,mul_comm ((F i).card : ℂ),mul_div_mul_right _ _ ht]

variable {n m l k : ℕ} [NeZero n] {G : Digits → Finset α}

def hist (n m : ℕ) (S : Finset α) (G : Digits → Finset α) (x : Point n) : ℝ :=
  if x ∈ region n m then weight S (G (digit x)) else 0

omit [NeZero n] in
lemma hist_code (hn : m ≤ n) {p : Digits} (hp : p ∈ digits m) :
    hist n m S G (code n p) = weight S (G p) := by
  rw [hist,ite_eq_left (show code n p ∈ region n m from mem_image_of_mem (code n) hp),digit_code hn hp]

lemma hist_sum (hn : m ≤ n) (S : Finset α) (G : Digits → Finset α) (f : Point n → ℂ) :
    (∑ x, (hist n m S G x:ℂ) * f x) =
      ∑ p ∈ digits m, (weight S (G p):ℂ) * f (code n p) := by
  rw [← sum_subset (subset_univ (region n m)) (fun x _ hx => by simp [hist,hx]),region_sum hn]
  exact sum_congr rfl fun p hp => by rw [hist_code hn hp]

lemma hist_law (hn : m ≤ n) (h : Parts (digits m) G S) (hp : S.Nonempty) :
    Law (hist n m S G) := by
  refine ⟨fun x => ?_,?_⟩
  · unfold hist
    split
    · exact weight_nn _ _
    exact le_rfl
  rw [← sum_subset (subset_univ (region n m)) (fun x _ hx => by simp [hist,hx]),region_sum hn,
    ← h.unit hp]
  exact sum_congr rfl fun p hp => hist_code hn hp

lemma hist_cap (hn : m ≤ n) (h : Parts (digits m) G S) (hp : S.Nonempty)
    (hc : ∀ p ∈ digits m, weight S (G p) * (m:ℝ)^4 ≤ 2.004) :
    Capped n m (hist n m S G) := by
  refine ⟨hist_law hn h hp,fun x hx => by simp [hist,hx],fun x => ?_⟩
  rw [hist]
  split
  · exact hc _ ((mem_region hn).mp ‹_›)
  norm_num

lemma hist_flat (hn : l*k ≤ n) {H : Digits → Finset α}
    (h : ∀ u ∈ digits l, Parts (digits k) (fun q => G (first k u + q)) (H u))
    (hc : ∀ p ∈ digits l, weight S (H p) * (l:ℝ)^4 ≤ 1+1/10^30) :
    Flat n l k (hist n (l*k) S G) := by
  intro u hu
  have he : block n k (hist n (l*k) S G) u = weight S (H u) := by
    rw [block,weight,(h u hu).count,sum_div]
    exact sum_congr rfl fun v hv => hist_code hn (first_add hu hv)
  rw [he]
  exact hc _ hu

end Quartic5.LogGrid

end
end
