import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.RealLeaves

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from FourierTools in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! Finite Fourier multipliers for block averages. -/

open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section

namespace Qrt2.Fejer

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Positive sign in the forward transform. -/
def wave (F : Γ → ℂ) (ξ : AddChar Γ ℂ) : ℂ := ∑ y, F y * ξ y

/-- The inverse transform has negative sign and probability normalization. -/
def synth (P : AddChar Γ ℂ → ℂ) (x : Γ) : ℂ := 𝔼 ξ, P ξ * ξ (-x)

/-- The absolute sum of the physical coefficients. -/
def anorm (P : AddChar Γ ℂ → ℂ) : ℝ := ∑ x, ‖synth P x‖

theorem anorm_nonneg (P : AddChar Γ ℂ → ℂ) : 0 ≤ anorm P :=
  sum_nonneg fun _ _ => norm_nonneg _

@[simp] theorem synth_wave (F : Γ → ℂ) (x : Γ) : synth (wave F) x = F x := by
  simp only [synth, wave, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [expect_sum_comm]
  simp only [← mul_expect, AddChar.expect_apply_eq_ite, sub_eq_zero]
  simp

@[simp] theorem wave_synth (P : AddChar Γ ℂ → ℂ) (ξ : AddChar Γ ℂ) :
    wave (synth P) ξ = P ξ := by
  simp only [wave, synth, expect_mul]
  rw [← expect_sum_comm]
  simp_rw [fun (ψ : AddChar Γ ℂ) (x : Γ) =>
    show P ψ * ψ (-x) * ξ x = P ψ * (ξ - ψ) x by rw [AddChar.sub_apply]; ring]
  simp only [← mul_sum, AddChar.sum_eq_ite, sub_eq_zero, expect_eq_sum_div_card, card_univ,
    AddChar.card_eq]
  have hc : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hc]

theorem synth_mul (P Q : AddChar Γ ℂ → ℂ) (x : Γ) :
    synth (P * Q) x = ∑ y, synth P y * synth Q (x - y) := by
  calc
    synth (P * Q) x = 𝔼 ξ, wave (synth P) ξ * Q ξ * ξ (-x) := by
      simp [synth, Pi.mul_apply]
    _ = 𝔼 ξ, ∑ y, synth P y * (Q ξ * ξ (-(x - y))) := by
      apply expect_congr rfl
      intro ξ _
      simp only [wave, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = _ := by simp only [expect_sum_comm, ← mul_expect, synth]

theorem synth_one (x : Γ) : synth 1 x = if x = 0 then 1 else 0 := by
  simp [synth, AddChar.expect_apply_eq_ite]

theorem anorm_one : anorm (1 : AddChar Γ ℂ → ℂ) = 1 := by
  simp [anorm, synth_one, apply_ite norm]

theorem anorm_mul_le (P Q : AddChar Γ ℂ → ℂ) :
    anorm (P * Q) ≤ anorm P * anorm Q := by
  simp only [anorm, synth_mul]
  refine (sum_le_sum fun x (_ : x ∈ univ) => norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have he (y : Γ) : ∑ x, ‖synth Q (x-y)‖ = anorm Q :=
    Equiv.sum_comp (Equiv.subRight y) (fun x => ‖synth Q x‖)
  simp only [he, ← sum_mul]
  rfl

theorem anorm_prod_le {ι : Type*} (s : Finset ι) (P : ι → AddChar Γ ℂ → ℂ) :
    anorm (∏ i ∈ s, P i) ≤ ∏ i ∈ s, anorm (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [anorm_one]
  | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi]
      exact (anorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (anorm_nonneg _))

theorem anorm_sub_le (P Q : AddChar Γ ℂ → ℂ) :
    anorm (P - Q) ≤ anorm P + anorm Q := by
  simp only [anorm, synth, Pi.sub_apply, sub_mul, expect_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_sub_le _ _

theorem anorm_sum_le {ι : Type*} (s : Finset ι) (P : ι → AddChar Γ ℂ → ℂ) :
    anorm (∑ i ∈ s, P i) ≤ ∑ i ∈ s, anorm (P i) := by
  have hf (ξ : AddChar Γ ℂ) : (∑ i ∈ s, P i) ξ = ∑ i ∈ s, P i ξ :=
    Finset.sum_apply ξ s P
  simp only [anorm, synth, hf, sum_mul, expect_sum_comm]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

theorem synth_mul_wave_le (P : AddChar Γ ℂ → ℂ) (F : Γ → ℂ)
    {K : ℝ} (hf : ∀ y, ‖F y‖ ≤ K) (x : Γ) :
    ‖synth (P * wave F) x‖ ≤ anorm P * K := by
  rw [synth_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [anorm, sum_mul]
  apply sum_le_sum
  intro y _
  rw [norm_mul, synth_wave]
  exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

variable {ι : Type*}

/-- An average with a prescribed phase on a finite collection of shifts. -/
def circle (s : Finset ι) (w : ι → Γ) (β : ι → ℂ) (ξ : AddChar Γ ℂ) : ℂ :=
  𝔼 a ∈ s, β a * ξ (w a)

theorem synth_circle_mul (s : Finset ι) (w : ι → Γ) (β : ι → ℂ)
    (P : AddChar Γ ℂ → ℂ) (x : Γ) :
    synth (circle s w β * P) x = 𝔼 a ∈ s, β a * synth P (x - w a) := by
  simp only [synth, Pi.mul_apply, circle, expect_mul, mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => expect_congr rfl fun ξ _ => ?_
  rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

theorem norm_expect_le_avg (s : Finset ι) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem anorm_circle_le {s : Finset ι} (hs : s.Nonempty) (w : ι → Γ)
    {β : ι → ℂ} (hβ : ∀ a ∈ s, ‖β a‖ = 1) :
    anorm (circle s w β) ≤ 1 := by
  rw [← mul_one (circle s w β)]
  unfold anorm
  simp only [synth_circle_mul]
  refine (sum_le_sum (fun x _ => norm_expect_le_avg _ _)).trans ?_
  rw [← expect_sum_comm]
  refine expect_le hs fun a ha => ?_
  simp only [norm_mul, hβ a ha, one_mul]
  rw [show (∑ x, ‖synth (1 : AddChar Γ ℂ → ℂ) (x - w a)‖) = anorm 1 from
    Equiv.sum_comp (Equiv.subRight (w a)) (fun x => ‖synth (1 : AddChar Γ ℂ → ℂ) x‖),
    anorm_one]


theorem synth_conj (P : AddChar Γ ℂ → ℂ) (x : Γ) :
    synth (fun ξ => conj (P ξ)) x = conj (synth P (-x)) := by
  simp only [synth, neg_neg, expect_eq_sum_div_card, map_div₀, map_natCast, map_sum,
    map_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

theorem anorm_conj (P : AddChar Γ ℂ → ℂ) :
    anorm (fun ξ => conj (P ξ)) = anorm P := by
  simp only [anorm, synth_conj, RCLike.norm_conj]
  exact Equiv.sum_comp (Equiv.neg Γ) (fun x => ‖synth P x‖)

theorem synth_circle_support (s : Finset ι) (w : ι → Γ) (β : ι → ℂ)
    {x : Γ} (hx : ∀ a ∈ s, w a ≠ x) : synth (circle s w β) x = 0 := by
  rw [← mul_one (circle s w β), synth_circle_mul, expect_eq_sum_div_card]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero (fun a ha => ?_)))
  rw [synth_one, ite_eq_right (sub_ne_zero.mpr (hx a ha).symm), mul_zero]


end Qrt2.Fejer

end
end

section

/-! A selected family of Fourier labels on one block. -/

open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section

namespace Qrt2.Fejer

variable {Γ A J : Type*} [AddCommGroup Γ] [Fintype Γ]
  [Fintype A] [Zero A] [Fintype J]

/-- A local average at the selected label. -/
def beam (w : A → Γ) (b : J → A → ℂ) (j : J) := circle univ w (b j)

/-- The total probability of keeping the block. -/
def detect (w : A → Γ) (b : J → A → ℂ) (ξ : AddChar Γ ℂ) : ℝ :=
  ∑ j, ‖beam w b j ξ‖ ^ 2

/-- Each selected mode is a separate label. The unused probability goes to one extra label. -/
def weight (w : A → Γ) (b : J → A → ℂ) (j : Option J) (ξ : AddChar Γ ℂ) : ℝ :=
  match j with
  | none => 1 - detect w b ξ
  | some k => ‖beam w b k ξ‖ ^ 2

/-- The inactive block contributes just the zero displacement. -/
def slots (j : Option J) : Finset A :=
  match j with
  | none => {0}
  | some _ => univ

def phase (b : J → A → ℂ) (j : Option J) (a : A) : ℂ :=
  match j with
  | none => 1
  | some k => b k a

/-- The multiplier left after removing the average over shifts. -/
def remnant (w : A → Γ) (b : J → A → ℂ) (j : Option J) (ξ : AddChar Γ ℂ) : ℂ :=
  match j with
  | none => 1 - ∑ k, beam w b k ξ * conj (beam w b k ξ)
  | some k => conj (beam w b k ξ)

omit [Fintype Γ] [Zero A] in
theorem weight_sum (w : A → Γ) (b : J → A → ℂ) (ξ : AddChar Γ ℂ) :
    ∑ j, weight w b j ξ = 1 := by
  rw [Fintype.sum_option]
  simp [weight, detect]

omit [Fintype Γ] [Zero A] in
theorem weight_nonneg {w : A → Γ} {b : J → A → ℂ} {ξ : AddChar Γ ℂ}
    (hd : detect w b ξ ≤ 1) (j : Option J) : 0 ≤ weight w b j ξ := by
  cases j
  · exact sub_nonneg.mpr hd
  · exact sq_nonneg _

omit [Fintype J] in
theorem slots_nonempty (j : Option J) : (slots (A := A) j).Nonempty := by
  cases j <;> simp [slots]

omit [Fintype A] [Zero A] [Fintype J] in
theorem phase_norm {b : J → A → ℂ} (hb : ∀ j a, ‖b j a‖ = 1) (j : Option J) (a : A) :
    ‖phase b j a‖ = 1 := by
  cases j <;> simp [phase, hb]

omit [Fintype Γ] in
theorem weight_factor {w : A → Γ} (hw : w 0 = 0) (b : J → A → ℂ)
    (j : Option J) (ξ : AddChar Γ ℂ) :
    (weight w b j ξ : ℂ) = circle (slots j) w (phase b j) ξ * remnant w b j ξ := by
  cases j
  · simp [weight, detect, circle, slots, phase, hw, remnant, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  · rename_i k
    change (↑(‖beam w b k ξ‖ ^ 2) : ℂ) = beam w b k ξ * conj (beam w b k ξ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [Fintype J] in
theorem beam_anorm (w : A → Γ) {b : J → A → ℂ} (hb : ∀ j a, ‖b j a‖ = 1)
    (j : J) : anorm (beam w b j) ≤ 1 :=
  anorm_circle_le univ_nonempty w (fun a _ => hb j a)

theorem remnant_anorm (w : A → Γ) {b : J → A → ℂ} (hb : ∀ j a, ‖b j a‖ = 1)
    (j : Option J) :
    anorm (remnant w b j) ≤ (Fintype.card J : ℝ) + 1 := by
  cases j with
  | some k =>
      change anorm (fun ξ => conj (beam w b k ξ)) ≤ _
      rw [anorm_conj]
      exact (beam_anorm w hb k).trans (by simp)
  | none =>
      let P (k : J) := beam w b k * fun ξ => conj (beam w b k ξ)
      have hP (k : J) : anorm (P k) ≤ 1 := by
        refine (anorm_mul_le _ _).trans ?_
        rw [anorm_conj]
        exact (mul_le_of_le_one_left (anorm_nonneg _) (beam_anorm w hb k)).trans
          (beam_anorm w hb k)
      have he : remnant w b none = 1 - ∑ k, P k := by
        ext ξ
        simp [remnant, Finset.sum_apply, P]
      rw [he]
      refine (anorm_sub_le _ _).trans ?_
      rw [anorm_one, add_comm]
      refine add_le_add_left ?_ _
      exact (anorm_sum_le _ P).trans ((sum_le_sum fun k _ => hP k).trans (by simp))

theorem weight_anorm {w : A → Γ} (hw : w 0 = 0) {b : J → A → ℂ}
    (hb : ∀ j a, ‖b j a‖ = 1) (j : Option J) :
    anorm (fun ξ => (weight w b j ξ : ℂ)) ≤ (Fintype.card J : ℝ) + 1 := by
  have he : (fun ξ => (weight w b j ξ : ℂ)) =
      circle (slots j) w (phase b j) * remnant w b j := funext (weight_factor hw b j)
  rw [he]
  refine (anorm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (anorm_nonneg _)
    (anorm_circle_le (slots_nonempty _) w (fun a _ => phase_norm hb _ a))).trans
    (remnant_anorm w hb j)


/-- Parseval in the normalization used for the local phases. -/
theorem wave_parseval (F : Γ → ℂ) :
    (𝔼 ξ, ‖wave F ξ‖ ^ 2) = ∑ x, ‖F x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [← expect_eq_sum_div_card]
  calc
    _ = 𝔼 ξ, ∑ x, wave F ξ * ξ (-x) * conj (F x) := by
      refine expect_congr rfl fun ξ _ => ?_
      conv_lhs => rhs; unfold wave
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [map_mul, AddChar.map_neg_eq_conj]
      ring
    _ = _ := by
      rw [expect_sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← expect_mul]
      exact congrArg (fun z => z * conj (F x)) (synth_wave F x)

section Selection

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem beam_full (w : H → Γ) (ξ : AddChar Γ ℂ) :
    ∑ j : AddChar H ℂ, ‖beam w (fun j : AddChar H ℂ => fun a => j a) j ξ‖ ^ 2 = 1 := by
  let F (a : H) := ξ (w a)
  have hm (j : AddChar H ℂ) :
      beam w (fun j : AddChar H ℂ => fun a => j a) j ξ = wave F j / Fintype.card H := by
    simp [beam, circle, wave, expect_eq_sum_div_card, F, mul_comm]
  have hp := wave_parseval F
  have hn (a : H) : ‖F a‖ = 1 := AddChar.norm_apply _ _
  simp only [hn, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    expect_eq_sum_div_card, AddChar.card_eq] at hp
  simp only [hm, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
  have hpos : (Fintype.card H : ℝ) ≠ 0 := by positivity
  rw [sq (Fintype.card H : ℝ), div_mul_eq_div_div, hp, div_self hpos]

theorem detect_le_one (w : H → Γ) (χ : J → AddChar H ℂ) (hχ : Function.Injective χ)
    (ξ : AddChar Γ ℂ) : detect w (fun j a => χ j a) ξ ≤ 1 := by
  let f (j : AddChar H ℂ) := ‖beam w (fun j : AddChar H ℂ => fun a => j a) j ξ‖ ^ 2
  change ∑ j, f (χ j) ≤ 1
  rw [← sum_image hχ.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
    (beam_full w ξ).le

end Selection

end Qrt2.Fejer

end
end

section

/-! A finite grid of one-dimensional Fourier averages. -/

open Finset Filter
open scoped Classical BigOperators Topology

noncomputable section
namespace Qrt2.Fejer

variable {m : ℕ} [NeZero m]

/-- The one-dimensional average at a specific frequency. -/
def pulse (z : ℂ) (j : ZMod m) : ℂ :=
  𝔼 x : ZMod m, ZMod.stdAddChar (j*x) * z^x.val

theorem pulse_sum {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j : ZMod m, ‖pulse z j‖ ^ 2 = 1 := by
  let F (x : ZMod m) := z^x.val
  have hf (x : ZMod m) : ‖F x‖ = 1 := by simp [F,norm_pow,hz]
  let e := Equiv.ofBijective ZMod.stdAddChar.mulShift
    ((Fintype.bijective_iff_injective_and_card ZMod.stdAddChar.mulShift).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar m),
        AddChar.card_eq.symm⟩)
  have he (j : ZMod m) : pulse z j = wave F (e j) / Fintype.card (ZMod m) := by
    simp [pulse,expect_eq_sum_div_card,wave,F,e,AddChar.mulShift_apply,mul_comm]
  have h := wave_parseval F
  simp only [hf, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, expect_eq_sum_div_card,
    AddChar.card_eq] at h
  simp only [he, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
  rw [Equiv.sum_comp e (fun ξ => ‖wave F ξ‖ ^ 2), sq (Fintype.card (ZMod m) : ℝ),
    div_mul_eq_div_div, h, div_self (by positivity)]

theorem pulse_geometric (z : ℂ) (j : ZMod m) :
    pulse z j = (∑ x ∈ range m, (ZMod.stdAddChar j * z) ^ x) / (m : ℂ) := by
  rw [pulse, expect_eq_sum_div_card, card_univ, ZMod.card]
  congr 1
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ he => ZMod.val_injective m he) ?_ ?_
  · exact fun y hy => ⟨y, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hy)⟩
  · intro x _
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm j]

theorem pulse_bound {z : ℂ} (hz : ‖z‖ = 1) (j : ZMod m) :
    ‖pulse z j‖ * ((m : ℝ) * ‖ZMod.stdAddChar j * z - 1‖) ≤ 2 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [pulse_geometric, norm_div, Complex.norm_natCast, ← mul_assoc, div_mul_cancel₀ _ hm,
    ← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow, AddChar.norm_apply, hz]; norm_num)

/- The elementary sine estimate follows the convention of Twenty.Bound,
   adapted there from @zhengjieji, Seven, 6 (108bb05fa), Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0 -/
theorem root_distance (j : ZMod m) :
    4 * |(j.valMinAbs : ℝ)| ≤ (m : ℝ) * ‖ZMod.stdAddChar j - 1‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  let t := (j.valMinAbs : ℝ)
  have ht : |t| * 2 ≤ m := by
    unfold t
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
      (ZMod.natAbs_valMinAbs_le j)
  have hphase : ZMod.stdAddChar j = Complex.exp (Complex.I * ((2 * Real.pi * t / m : ℝ) : ℂ)) := by
    have he := ZMod.stdAddChar_coe (N := m) j.valMinAbs
    rw [ZMod.coe_valMinAbs] at he
    rw [he]
    unfold t
    push_cast
    congr 1
    ring
  rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : |2 * Real.pi * t / m / 2| = Real.pi * |t| / m := by
    rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi),
      abs_of_pos hm, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have hs : |2 * Real.pi * t / m / 2| ≤ Real.pi / 2 := by
    rw [ha, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.mul_abs_le_abs_sin hs) (by norm_num : (0:ℝ) ≤ 2)) hm.le)
  rw [ha]
  change 4 * |t| ≤ _
  field_simp
  norm_num [mul_comm]

/-- Compare all other positions to a nearest root, using the balanced integer lift. -/
theorem root_apart {z : ℂ} (hz : ‖z‖ = 1) {r : ZMod m}
    (hr : ∀ j : ZMod m, ‖ZMod.stdAddChar r * z - 1‖ ≤ ‖ZMod.stdAddChar j * z - 1‖) (j : ZMod m) :
    2 * |((j-r).valMinAbs : ℝ)| ≤ m * ‖ZMod.stdAddChar j * z - 1‖ := by
  have he : ‖ZMod.stdAddChar (j-r) - 1‖ =
      ‖ZMod.stdAddChar j * z - ZMod.stdAddChar r * z‖ := by
    have h : (ZMod.stdAddChar (j-r) - 1) * (ZMod.stdAddChar r * z) =
        ZMod.stdAddChar j * z - ZMod.stdAddChar r * z := by
      rw [sub_mul, one_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [← h, norm_mul, norm_mul, AddChar.norm_apply, hz, one_mul, mul_one]
  have h := root_distance (j-r)
  rw [he] at h
  have hb : ‖ZMod.stdAddChar j * z - ZMod.stdAddChar r * z‖ ≤
      2 * ‖ZMod.stdAddChar j * z - 1‖ := by
    have he' := norm_sub_le (ZMod.stdAddChar j * z - 1) (ZMod.stdAddChar r * z - 1)
    rw [sub_sub_sub_cancel_right] at he'
    exact he'.trans (by linarith [hr j])
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0:ℝ) ≤ _)]


theorem pulse_tail {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    {r : ZMod m} (hr : ∀ j : ZMod m,
      ‖ZMod.stdAddChar r * z - 1‖ ≤ ‖ZMod.stdAddChar j * z - 1‖)
    (j : ZMod m) (h : m * ‖z'-z‖ < |((j-r).valMinAbs : ℝ)|) :
    ‖pulse z' j‖ ^ 2 ≤ 4 * (1 / (((j-r).valMinAbs : ℝ) ^ 2)) := by
  have ht := norm_sub_le (ZMod.stdAddChar j * z' - 1) (ZMod.stdAddChar j * (z'-z))
  rw [mul_sub, sub_sub_sub_cancel_left, ← mul_sub, norm_mul _ (z'-z),
    AddChar.norm_apply, one_mul] at ht
  have hk : |((j-r).valMinAbs : ℝ)| ≤ m * ‖ZMod.stdAddChar j * z' - 1‖ := by
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m : (0:ℝ) ≤ _), root_apart hz hr j]
  have hn : 0 < |((j-r).valMinAbs : ℝ)| :=
    lt_of_le_of_lt (by positivity) h
  have hb : ‖pulse z' j‖ ≤ 2 / |((j-r).valMinAbs : ℝ)| :=
    (le_div_iff₀ hn).mpr ((mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
      (pulse_bound hz' j))
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [div_pow, sq_abs]; ring)

/-- A finite set can absorb the entire exceptional part of the summable envelope. -/
theorem tail_cut {ε C : ℝ} (hε : 0 < ε) :
    ∃ B : Finset ℤ, (∀ k : ℤ, k ∉ B → C < |(k:ℝ)|) ∧
      ∀ U : Finset ℤ, Disjoint B U → ∑ k ∈ U, 4 * (1 / ((k:ℝ)^2)) ≤ ε := by
  let f (k : ℤ) : ℝ := 4 * (1 / ((k:ℝ)^2))
  have hs : Summable f := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left 4
  have hh : Tendsto (fun B : Finset ℤ => ∑ k ∈ B, f k) atTop (𝓝 (∑' k, f k)) := hs.hasSum
  obtain ⟨D,hD⟩ := (hh.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨D ∪ Icc (-(N:ℤ)) (N:ℤ), ?_, ?_⟩
  · intro k hk
    by_contra! h
    have hl : |k| ≤ (N:ℤ) := by exact_mod_cast h.trans hN.le
    exact hk (mem_union_right _ (mem_Icc.mpr (abs_le.mp hl)))
  · intro U hU
    have hdisj : Disjoint D U := Disjoint.mono_left subset_union_left hU
    have h := hs.sum_le_tsum (D ∪ U) (fun k _ => by unfold f; positivity)
    rw [sum_union hdisj] at h
    change (∑ k ∈ U, f k) ≤ ε
    linarith



theorem pulse_capture {ε C : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ m : ℕ, [NeZero m] → ∀ z : ℂ, ‖z‖ = 1 →
      ∃ U : Finset (ZMod m), U.card ≤ R ∧ ∀ z' : ℂ, ‖z'‖ = 1 → m * ‖z'-z‖ ≤ C →
        1 - ε ≤ ∑ j ∈ U, ‖pulse z' j‖ ^ 2 := by
  obtain ⟨B,hb,hB⟩ := tail_cut (C := C) hε
  refine ⟨B.card, ?_⟩
  intro k hk z hz
  obtain ⟨r,_,hr⟩ := exists_min_image (univ : Finset (ZMod k))
    (fun j => ‖ZMod.stdAddChar j * z - 1‖) univ_nonempty
  let f (j : ZMod k) := (j-r).valMinAbs
  have hf : Function.Injective f := by
    intro j j' h
    have h' := congrArg (fun n : ℤ => (n : ZMod k)) h
    simpa [f, ZMod.coe_valMinAbs] using h'
  let U := univ.filter fun j => f j ∈ B
  refine ⟨U, ?_, ?_⟩
  · rw [← card_image_of_injective U hf]
    apply card_le_card
    intro _ he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2
  intro z' hz' hz''
  let V := univ \ U
  have ho (j : ZMod k) (hj : j ∈ V) : f j ∉ B :=
    fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hd : Disjoint B (V.image f) := by
    apply Finset.disjoint_left.mpr
    intro _ he h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ho j hj he
  have h := hB _ hd
  rw [sum_image hf.injOn] at h
  have htail : ∑ j ∈ V, ‖pulse z' j‖ ^ 2 ≤ ε := by
    refine (sum_le_sum (fun j hj => ?_)).trans h
    exact pulse_tail hz hz' (fun j => hr j (mem_univ _)) j
      (lt_of_le_of_lt hz'' (hb _ (ho j hj)))
  have htotal : ∑ j ∈ V, ‖pulse z' j‖ ^ 2 + ∑ j ∈ U, ‖pulse z' j‖ ^ 2 = 1 := by
    rw [show V = univ \ U from rfl, sum_sdiff (subset_univ _), pulse_sum hz']
  linarith

/-- The tensor product of four normalized squared averages. -/
def prism (z : Fin 4 → ℂ) (j : Fin 4 → ZMod m) : ℝ :=
  ∏ i, ‖pulse (z i) (j i)‖ ^ 2

theorem prism_sum {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ∑ j : Fin 4 → ZMod m, prism z j = 1 := by
  unfold prism
  rw [← Fintype.prod_sum (fun i (j : ZMod m) => ‖pulse (z i) j‖ ^ 2)]
  exact prod_eq_one fun i _ => pulse_sum (hz i)

theorem prism_capture {ε C : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ R : ℕ, ∀ m : ℕ, [NeZero m] → ∀ z : Fin 4 → ℂ, (∀ i, ‖z i‖ = 1) →
      ∃ U : Finset (Fin 4 → ZMod m), U.card ≤ R ∧
        ∀ z' : Fin 4 → ℂ, (∀ i, ‖z' i‖ = 1) → (∀ i, m * ‖z' i-z i‖ ≤ C) →
          1 - ε ≤ ∑ j ∈ U, prism z' j := by
  obtain ⟨R,hR⟩ := pulse_capture (C := C) (show 0 < ε/4 by positivity)
  refine ⟨R^4,?_⟩
  intro k hk z hz
  choose A hA ha using fun i => hR k (z i) (hz i)
  refine ⟨Fintype.piFinset A, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    exact (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hA i)).trans_eq (by simp)
  intro z' hz' hd
  unfold prism
  rw [← prod_univ_sum A (fun i (j : ZMod k) => ‖pulse (z' i) j‖ ^ 2)]
  refine le_trans (b := ∏ _ : Fin 4, (1 - ε/4)) ?_ ?_
  · simp only [prod_const, card_univ, Fintype.card_fin]
    nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 24 - 4*ε by linarith), sq_nonneg (ε^2)]
  · exact prod_le_prod₀ (fun _ _ => by linarith) fun i _ => ha i _ (hz' i) (hd i)


end Qrt2.Fejer

end
end

section

/-! Products of finite labels and the corresponding physical shifts. -/

open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section

namespace Qrt2.Fejer

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι]
  {A J : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Zero (A i)] [∀ i, Fintype (J i)]

abbrev Label (J : ι → Type*) := ∀ i, Option (J i)

/-- The probability of a full label at a frequency. -/
def phi (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (l : Label J) (ξ : AddChar Γ ℂ) :
    ℝ := ∏ i, weight (w i) (b i) (l i) ξ

/-- A multiplier encoding the residual physical coefficients. -/
def coef (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (l : Label J) :
    AddChar Γ ℂ → ℂ :=
  ∏ i, remnant (w i) (b i) (l i)

/-- The collected score from all active blocks. -/
def score (r : ι → ℝ) (l : Label J) : ℝ := ∑ i, if l i = none then 0 else r i

/-- The possible words in a label, using only the zero slot in an inactive block. -/
def words (A : ι → Type*) [∀ i, Fintype (A i)] [∀ i, Zero (A i)]
    (l : Label J) : Finset (∀ i, A i) :=
  Fintype.piFinset fun i => slots (l i)

def offset (w : ∀ i, A i → Γ) (p : ∀ i, A i) : Γ := ∑ i, w i (p i)

def amplitude (b : ∀ i, J i → A i → ℂ) (l : Label J) (p : ∀ i, A i) : ℂ :=
  ∏ i, phase (b i) (l i) (p i)

omit [Fintype Γ] [∀ i, Zero (A i)] in
theorem phi_sum (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (ξ : AddChar Γ ℂ) :
    ∑ l, phi w b l ξ = 1 := by
  unfold phi
  rw [← Fintype.prod_sum (fun i j => weight (w i) (b i) j ξ)]
  exact prod_eq_one fun i _ => weight_sum _ _ _

omit [Fintype Γ] [∀ i, Zero (A i)] in
theorem phi_nonneg {w : ∀ i, A i → Γ} {b : ∀ i, J i → A i → ℂ}
    {ξ : AddChar Γ ℂ} (hd : ∀ i, detect (w i) (b i) ξ ≤ 1)
    (l : Label J) : 0 ≤ phi w b l ξ :=
  prod_nonneg fun i _ => weight_nonneg (hd i) (l i)

theorem label_card (J : ι → Type*) [∀ i, Fintype (J i)] :
    Fintype.card (Label J) = ∏ i, (Fintype.card (J i) + 1) := by
  simp [Label, Fintype.card_pi]

omit [∀ i, Fintype (J i)] in
theorem score_nonneg {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (l : Label J) : 0 ≤ score r l := by
  exact sum_nonneg fun i _ => by split <;> simp [hr i]

omit [∀ i, Fintype (J i)] in
theorem score_le {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (l : Label J) :
    score r l ≤ ∑ i, r i := by
  exact sum_le_sum fun i _ => by split <;> simp [hr i]

omit [Fintype Γ] [∀ i, Zero (A i)] in
theorem phi_score (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ)
    (r : ι → ℝ) (ξ : AddChar Γ ℂ) :
    ∑ l, score r l * phi w b l ξ = ∑ i, r i * detect (w i) (b i) ξ := by
  simp only [score, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let P (j : ι) (k : Option (J j)) : ℝ :=
    (if j = i then if k = none then 0 else r i else 1) * weight (w j) (b j) k ξ
  have hp (l : Label J) :
      (if l i = none then 0 else r i) * phi w b l ξ = ∏ j, P j (l j) := by
    simp only [P, prod_mul_distrib, phi]
    congr 1
    rw [prod_eq_single i]
    · simp
    · exact fun j _ h => by simp [h]
    · simp
  simp_rw [hp]
  rw [← Fintype.prod_sum P, prod_eq_single i]
  · rw [Fintype.sum_option]
    simp [P, weight, detect, mul_sum]
  · intro j _ h
    simp only [P, ite_eq_right h, one_mul]
    exact weight_sum _ _ _
  · simp

omit [∀ i, Fintype (J i)] in
theorem words_card (l : Label J) :
    (words A l).card = ∏ i, if l i = none then 1 else Fintype.card (A i) := by
  rw [words, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  cases h : l i <;> simp [slots]

omit [∀ i, Fintype (J i)] in
theorem words_nonempty (l : Label J) : (words A l).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp only [words, Fintype.mem_piFinset]
  intro i
  cases l i <;> simp [slots]

omit [∀ i, Fintype (J i)] in
theorem words_log_card (l : Label J) :
    Real.log ((words A l).card : ℝ) = score (fun i => Real.log (Fintype.card (A i) : ℝ)) l := by
  rw [words_card, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun i _ => ?_
    split <;> simp
  · intro i _
    split <;> simp [Fintype.card_ne_zero]

omit [∀ i, Fintype (J i)] [∀ i, Fintype (A i)] [∀ i, Zero (A i)] in
theorem amplitude_norm {b : ∀ i, J i → A i → ℂ} (hb : ∀ i j a, ‖b i j a‖ = 1)
    (l : Label J) (p : ∀ i, A i) : ‖amplitude b l p‖ = 1 := by
  rw [amplitude, norm_prod]
  exact prod_eq_one fun i _ => phase_norm (hb i) (l i) (p i)


omit [Fintype Γ] [∀ i, Fintype (J i)] in
theorem words_circle (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ)
    (l : Label J) (ξ : AddChar Γ ℂ) :
    circle (words A l) (offset w) (amplitude b l) ξ =
    ∏ i, circle (slots (l i)) (w i) (phase (b i) (l i)) ξ := by
  have hf (p : ∀ i, A i) (s : Finset ι) :
      ξ (∑ i ∈ s, w i (p i)) = ∏ i ∈ s, ξ (w i (p i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs => simp [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, hs]
  simp only [circle, expect_eq_sum_div_card, words, Fintype.card_piFinset,
    Nat.cast_prod, prod_div_distrib]
  rw [prod_univ_sum]
  simp only [amplitude, offset, hf, prod_mul_distrib]

omit [Fintype Γ] in
theorem phi_eq {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    (b : ∀ i, J i → A i → ℂ) (l : Label J) :
    (fun ξ => (phi w b l ξ : ℂ)) =
      circle (words A l) (offset w) (amplitude b l) * coef w b l := by
  funext ξ
  rw [Pi.mul_apply, words_circle, coef, Finset.prod_apply, ← prod_mul_distrib,
    phi, Complex.ofReal_prod]
  exact prod_congr rfl (fun i _ => weight_factor (hw i) (b i) (l i) ξ)

theorem coef_anorm (w : ∀ i, A i → Γ) {b : ∀ i, J i → A i → ℂ}
    (hb : ∀ i j a, ‖b i j a‖ = 1) (l : Label J) :
    anorm (coef w b l) ≤ Fintype.card (Label J) := by
  rw [label_card, Nat.cast_prod]
  refine (anorm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ => anorm_nonneg _) (fun i _ => ?_))
  simpa only [Nat.cast_add, Nat.cast_one] using remnant_anorm (w i) (hb i) (l i)

theorem phi_anorm {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    {b : ∀ i, J i → A i → ℂ} (hb : ∀ i j a, ‖b i j a‖ = 1) (l : Label J) :
    anorm (fun ξ => (phi w b l ξ : ℂ)) ≤ Fintype.card (Label J) := by
  rw [phi_eq hw]
  refine (anorm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (anorm_nonneg _)
    (anorm_circle_le (words_nonempty _) (offset w) (fun p _ => amplitude_norm hb _ p))).trans
    (coef_anorm _ hb _)

/-- The two physical functions on a label. -/
def part (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (l : Label J) (F : Γ → ℂ) : Γ → ℂ :=
  synth ((fun ξ => (phi w b l ξ : ℂ)) * wave F)

def source (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ) (l : Label J) (F : Γ → ℂ) : Γ → ℂ :=
  synth (coef w b l * wave F)

theorem part_eq {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    (b : ∀ i, J i → A i → ℂ) (l : Label J) (F : Γ → ℂ) (x : Γ) :
    part w b l F x =
      𝔼 p ∈ words A l, amplitude b l p * source w b l F (x - offset w p) := by
  rw [part, phi_eq hw, mul_assoc, synth_circle_mul]
  rfl

theorem part_bound {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    {b : ∀ i, J i → A i → ℂ} (hb : ∀ i j a, ‖b i j a‖ = 1)
    (l : Label J) {F : Γ → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (x : Γ) :
    ‖part w b l F x‖ ≤ Fintype.card (Label J) := by
  refine (synth_mul_wave_le _ _ hF x).trans ?_
  rw [mul_one]
  exact phi_anorm hw hb _

theorem source_bound (w : ∀ i, A i → Γ) {b : ∀ i, J i → A i → ℂ}
    (hb : ∀ i j a, ‖b i j a‖ = 1) (l : Label J)
    {F : Γ → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (x : Γ) :
    ‖source w b l F x‖ ≤ Fintype.card (Label J) := by
  refine (synth_mul_wave_le _ _ hF x).trans ?_
  rw [mul_one]
  exact coef_anorm _ hb _



/-- The actual set of shifts. -/
def patch (w : ∀ i, A i → Γ) (l : Label J) : Finset Γ :=
  (words A l).image (offset w)

omit [Fintype Γ] [∀ i, Fintype (J i)] in
theorem patch_card {w : ∀ i, A i → Γ} (hinj : Function.Injective (offset w))
    (l : Label J) : (patch w l).card = (words A l).card :=
  card_image_of_injective _ hinj

omit [Fintype Γ] [∀ i, Fintype (J i)] in
theorem patch_log_card {w : ∀ i, A i → Γ} (hinj : Function.Injective (offset w))
    (l : Label J) :
    Real.log ((patch w l).card : ℝ) = score (fun i => Real.log (Fintype.card (A i) : ℝ)) l :=
  by rw [patch_card hinj, words_log_card]

/-- The average can be indexed by the shifts themselves once the words are distinct. -/
theorem part_patch {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    (hinj : Function.Injective (offset w)) {b : ∀ i, J i → A i → ℂ}
    (hb : ∀ i j a, ‖b i j a‖ = 1) (l : Label J) :
    ∃ β : Γ → ℂ, (∀ y, ‖β y‖ = 1) ∧ ∀ F : Γ → ℂ, ∀ x,
      part w b l F x = 𝔼 y ∈ patch w l, β y * source w b l F (x - y) := by
  refine ⟨fun y => amplitude b l (Function.invFun (offset w) y),
    fun _ => amplitude_norm hb _ _, fun F x => ?_⟩
  rw [part_eq hw, expect_eq_sum_div_card, expect_eq_sum_div_card, patch_card hinj,
    patch, sum_image hinj.injOn]
  simp [Function.leftInverse_invFun hinj _]


end Qrt2.Fejer

end
end

section

/-! Entropy budgets attached to finite physical blocks. -/

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Qrt2.Fejer

variable {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]

/-- The overhead can be estimated independently of the number of strategies. -/
theorem label_budget {L κ : ℝ} (hκ : 0 ≤ κ) (r : ι → ℝ) (h : ∑ i, r i ≤ L)
    (hc : ∀ i, Real.log ((Fintype.card (J i) : ℝ) + 1) ≤ κ * r i) :
    (Fintype.card (Label J) : ℝ) ≤ Real.exp (κ * L) := by
  apply (Real.log_le_iff_le_exp (by positivity : 0 < (Fintype.card (Label J) : ℝ))).mp
  rw [label_card, Nat.cast_prod, Real.log_prod]
  · refine (sum_le_sum (g := fun i => κ * r i) ?_).trans ?_
    · intro i _
      simpa only [Nat.cast_add, Nat.cast_one] using hc i
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h hκ
  · intro i _
    positivity

/-- Score in logarithmic units relative to a chosen ambient scale. -/
def level (A : ι → Type*) [∀ i, Fintype (A i)] (L : ℝ) (l : Label J) : ℝ :=
  score (fun i => Real.log (Fintype.card (A i) : ℝ) / L) l

variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Zero (A i)]

omit [∀ i, Fintype (J i)] in
theorem level_nonneg {L : ℝ} (hL : 0 ≤ L) (l : Label J) : 0 ≤ level A L l := by
  apply score_nonneg
  intro i
  refine div_nonneg (Real.log_nonneg ?_) hL
  exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (A i))

omit [∀ i, Fintype (J i)] in
theorem level_le_one {L : ℝ} (hL : 0 < L)
    (ht : ∑ i, Real.log (Fintype.card (A i) : ℝ) ≤ L) (l : Label J) :
    level A L l ≤ 1 := by
  unfold level
  apply (score_le (fun i => div_nonneg (Real.log_nonneg (by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (A i)))) hL.le) l).trans
  rw [← sum_div]
  exact (div_le_one hL).mpr ht

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

omit [Fintype Γ] [∀ i, Fintype (J i)] in
theorem patch_level {w : ∀ i, A i → Γ} (hinj : Function.Injective (offset w))
    {L : ℝ} (hL : 0 < L) (l : Label J) :
    (patch w l).card = Real.exp (level A L l * L) := by
  have hc : 0 < ((patch w l).card : ℝ) := by
    rw [patch_card hinj]
    exact_mod_cast (words_nonempty l).card_pos
  conv_lhs => rw [← Real.exp_log hc]
  rw [patch_log_card hinj, level, score, score, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split
  · simp
  · exact (div_mul_cancel₀ _ hL.ne').symm

omit [Fintype Γ] [∀ i, Zero (A i)] in
theorem phi_level (w : ∀ i, A i → Γ) (b : ∀ i, J i → A i → ℂ)
    (L : ℝ) (ξ : AddChar Γ ℂ) :
    ∑ l, level A L l * phi w b l ξ =
      (∑ i, Real.log (Fintype.card (A i) : ℝ) * detect (w i) (b i) ξ) / L := by
  unfold level
  rw [phi_score, sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

section Rounding

variable {I : Type*} [Fintype I]

/-- Removing a low layer or rounding scores down loses only the mesh width. -/
theorem weighted_rounding (p a r : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {δ : ℝ} (hr : ∀ i, a i ≤ r i + δ) :
    ∑ i, a i * p i ≤ (∑ i, r i * p i) + δ := by
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hr i) (hp i))).trans ?_
  simp only [add_mul, sum_add_distrib, ← mul_sum, ht, mul_one, le_refl]

end Rounding
end Qrt2.Fejer

end
end

section

/-! Concentration for a finite product of independent, non-identical finite experiments. -/

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Qrt2.Fejer

/-- The exponential moment of a centered variable bounded by its block length. -/
theorem finite_mgf {J : Type*} [Fintype J] {p x : J → ℝ}
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) (hm : ∑ j, p j * x j = 0)
    {r : ℝ} (hr : 0 ≤ r) (hx : ∀ j, |x j| ≤ r) (t : ℝ) :
    ∑ j, p j * Real.exp (t * x j) ≤ Real.exp (t ^ 2 * r ^ 2 / 2) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    have h0 (j : J) : x j = 0 := abs_nonpos_iff.mp (hx j)
    simp [h0, ht]
  have he (j : J) :
      p j * Real.exp (t * x j) ≤ p j * Real.cosh (t * r) +
        (p j * x j) * (Real.sinh (t * r) / r) := by
    have hu : |x j / r| ≤ 1 := by
      rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
      exact hx j
    have hk := Real.exp_mul_le_cosh_add_mul_sinh hu (t * r)
    rw [show x j / r * (t * r) = t * x j by field_simp] at hk
    exact (mul_le_mul_of_nonneg_left hk (hp j)).trans_eq (by ring)
  refine (sum_le_sum (fun j _ => he j)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ht, hm, zero_mul, add_zero, one_mul,
    ← mul_pow]
  exact Real.cosh_le_exp_half_sq _

section Product

variable {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]

theorem product_mgf {p x : ∀ i, J i → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    (hm : ∀ i, ∑ j, p i j * x i j = 0) {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hx : ∀ i j, |x i j| ≤ r i) (t : ℝ) :
    ∑ l : ∀ i, J i, (∏ i, p i (l i)) * Real.exp (t * ∑ i, x i (l i)) ≤
      Real.exp (t ^ 2 * (∑ i, r i ^ 2) / 2) := by
  calc
    _ = ∏ i, ∑ j, p i j * Real.exp (t * x i j) := by
      rw [Fintype.prod_sum]
      simp only [mul_sum, Real.exp_sum, prod_mul_distrib]
    _ ≤ ∏ i, Real.exp (t ^ 2 * r i ^ 2 / 2) := by
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (hp i j) (Real.exp_pos _).le)
        (fun i _ => finite_mgf (hp i) (ht i) (hm i) (hr i) (hx i) _)
    _ = _ := by rw [← Real.exp_sum, ← sum_div, ← mul_sum]

/-- Two-sided deviation estimate. The budget can be any positive upper bound on
the sum of the squared lengths, so it need not be sharp. -/
theorem centered_concentration {p x : ∀ i, J i → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    (hm : ∀ i, ∑ j, p i j * x i j = 0) {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hx : ∀ i j, |x i j| ≤ r i)
    {V δ : ℝ} (hV : 0 < V) (hv : ∑ i, r i ^ 2 ≤ V) (hδ : 0 ≤ δ) :
    (∑ l : ∀ i, J i, if δ ≤ |∑ i, x i (l i)| then ∏ i, p i (l i) else 0) ≤
      2 * Real.exp (-(δ ^ 2) / (2 * V)) := by
  let t := δ / V
  have ht0 : 0 ≤ t := div_nonneg hδ hV.le
  let val (l : ∀ i, J i) := ∑ i, x i (l i)
  let prob (l : ∀ i, J i) := ∏ i, p i (l i)
  have hp0 (l : ∀ i, J i) : 0 ≤ prob l := prod_nonneg fun i _ => hp i _
  have hpoint (l : ∀ i, J i) :
      (if δ ≤ |val l| then prob l else 0) * Real.exp (t * δ) ≤
        prob l * Real.exp (t * val l) + prob l * Real.exp (-t * val l) := by
    have h₁ := mul_nonneg (hp0 l) (Real.exp_pos (t * val l)).le
    have h₂ := mul_nonneg (hp0 l) (Real.exp_pos (-t * val l)).le
    split
    · rename_i h
      rcases le_abs.mp h with h | h
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht0)) (hp0 l)) h₂
      · refine le_add_of_nonneg_of_le h₁ (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ?_) (hp0 l))
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left h ht0
    · rw [zero_mul]
      exact add_nonneg h₁ h₂
  have hm₁ := product_mgf hp ht hm hr hx t
  have hm₂ := product_mgf hp ht hm hr hx (-t)
  rw [neg_sq] at hm₂
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * δ))
  rw [sum_mul]
  refine (sum_le_sum (fun l _ => hpoint l)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add hm₁ hm₂).trans ?_
  rw [← two_mul, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg t))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  dsimp [t]
  field_simp
  ring

/-- Each experiment may include a choice of block length and an internal sequence of labels.
Only its total score and the width of its range enter this inequality. -/
theorem concentration {p x : ∀ i, J i → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ r i)
    {V δ : ℝ} (hV : 0 < V) (hv : ∑ i, r i ^ 2 ≤ V) (hδ : 0 ≤ δ) :
    (∑ l : ∀ i, J i, if δ ≤ |(∑ i, x i (l i)) - ∑ i, ∑ j, p i j * x i j|
      then ∏ i, p i (l i) else 0) ≤ 2 * Real.exp (-(δ ^ 2) / (2 * V)) := by
  let μ (i : ι) := ∑ j, p i j * x i j
  have hm (i : ι) : ∑ j, p i j * (x i j - μ i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, one_mul, μ, sub_self]
  have hb (i : ι) : 0 ≤ μ i ∧ μ i ≤ r i := by
    refine ⟨sum_nonneg fun j _ => mul_nonneg (hp i j) (hx i j).1,
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx i j).2 (hp i j)).trans ?_⟩
    rw [← sum_mul, ht, one_mul]
  have hu (i : ι) (j : J i) : |x i j - μ i| ≤ r i := by
    rw [abs_le]
    constructor <;> linarith only [(hb i).1, (hb i).2, (hx i j).1, (hx i j).2]
  simpa only [sum_sub_distrib, μ] using
    centered_concentration (x := fun i j => x i j - μ i) hp ht hm hr hu hV hv hδ

/-- A convenient estimate for nonuniform lengths. -/
theorem variance_budget {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {V : ℝ} (hv : 0 ≤ V) (hu : ∀ i, r i ≤ V) (ht : ∑ i, r i ≤ 1) :
    ∑ i, r i ^ 2 ≤ V := by
  refine (sum_le_sum (fun i _ =>
    show r i ^ 2 ≤ V * r i by rw [sq]; exact mul_le_mul_of_nonneg_right (hu i) (hr i))).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right hv ht

end Product
end Qrt2.Fejer

end
end

section

/-! Fourier energy with a subprobability of labels at each frequency. -/

open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section

namespace Qrt2.Fejer

variable {Γ ι ζ : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι] [Fintype ζ]

/-- Total energy, using the unnormalized forward transform. -/
def gain (F : Γ → ℂ) (a : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) : ℝ :=
  𝔼 ξ, (∑ i, a i * φ i ξ) * ‖wave F ξ‖ ^ 2

/-- The test function belonging to a single frequency weight. -/
def piece (F : Γ → ℂ) (φ : ι → AddChar Γ ℂ → ℝ) (i : ι) : Γ → ℂ :=
  synth ((fun ξ => (φ i ξ : ℂ)) * wave F)

theorem gain_nonneg (F : Γ → ℂ) {a : ι → ℝ} {φ : ι → AddChar Γ ℂ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ i ξ, 0 ≤ φ i ξ) :
    0 ≤ gain F a φ :=
  expect_nonneg fun _ _ => mul_nonneg
    (sum_nonneg fun i _ => mul_nonneg (ha i) (hp i _)) (sq_nonneg _)

omit [Fintype ι] in
theorem wave_piece (F : Γ → ℂ) (φ : ι → AddChar Γ ℂ → ℝ)
    (i : ι) (ξ : AddChar Γ ℂ) :
    wave (piece F φ i) ξ = (φ i ξ : ℂ) * wave F ξ := wave_synth _ _

theorem wave_mixed (F : Γ → ℂ) (a : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ)
    (d : ι → ℂ) (ξ : AddChar Γ ℂ) :
    wave (fun x => ∑ i, d i * (a i : ℂ) * piece F φ i x) ξ =
      (∑ i, (φ i ξ : ℂ) * (d i * (a i : ℂ))) * wave F ξ := by
  unfold wave
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← mul_sum]
  change d i * ((a i : ℂ) * wave (piece F φ i) ξ) =
    (φ i ξ : ℂ) * (d i * ((a i : ℂ) * wave F ξ))
  rw [wave_piece]
  ring

theorem wave_inner (G F : Γ → ℂ) :
    ∑ x, G x * conj (F x) = 𝔼 ξ, wave G ξ * conj (wave F ξ) := by
  have hc (ξ : AddChar Γ ℂ) : conj (wave F ξ) = ∑ x, conj (F x) * conj (ξ x) := by
    simp only [wave, map_sum, map_mul]
  simp only [hc, mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [show ∀ ξ : AddChar Γ ℂ,
      wave G ξ * (conj (F x) * conj (ξ x)) = wave G ξ * ξ (-x) * conj (F x) from
      fun _ => by rw [AddChar.map_neg_eq_conj]; ring]
  rw [← expect_mul]
  exact congrArg (fun t => t * conj (F x)) (synth_wave G x).symm

theorem gain_inner (F : Γ → ℂ) (a : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) :
    ∑ x, (∑ i, (a i : ℂ) * piece F φ i x) * conj (F x) = (gain F a φ : ℂ) := by
  rw [wave_inner, gain, expect_eq_sum_div_card, expect_eq_sum_div_card]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  refine congrArg (· / (Fintype.card (AddChar Γ ℂ) : ℂ)) (sum_congr rfl fun ξ _ => ?_)
  have hf := wave_mixed F a φ (fun _ => 1) ξ
  simp only [one_mul] at hf
  rw [hf, mul_assoc]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem gain_pairing (F : Γ → ℂ) (a : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ) :
    ∑ x, F x * conj (∑ i, (a i : ℂ) * piece F φ i x) = (gain F a φ : ℂ) := by
  have he := congrArg (starRingEnd ℂ) (gain_inner F a φ)
  simpa only [map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_comm] using he

theorem mixture_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1)
    (f : ι → ℂ) : ‖∑ i, (p i : ℂ) * f i‖ ^ 2 ≤ ∑ i, p i * ‖f i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hc : (∑ i, ‖(p i : ℂ) * f i‖) ^ 2 ≤ (∑ i, p i) * ∑ i, p i * ‖f i‖ ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hp i)
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp _)]
    exact le_of_eq (by ring)
  exact hc.trans (mul_le_of_le_one_left
    (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) ht)

theorem gram_pointwise {a p : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i ≤ 1) (c : ι → ζ → ℂ) {D : ℝ}
    (hc : ∀ i, a i * ∑ z, ‖c i z‖ ^ 2 ≤ D) :
    ∑ z, ‖∑ i, (p i : ℂ) * (c i z * (a i : ℂ))‖ ^ 2 ≤ D * ∑ i, a i * p i := by
  refine (sum_le_sum (fun z _ => mixture_le hp ht (fun i => c i z * (a i : ℂ)))).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i), mul_pow, ← mul_sum, ← sum_mul]
  exact (le_of_eq (by ring : p i * ((∑ z, ‖c i z‖ ^ 2) * a i ^ 2) =
      (a i * ∑ z, ‖c i z‖ ^ 2) * (a i * p i))).trans
    (mul_le_mul_of_nonneg_right (hc i) (mul_nonneg (ha i) (hp i)))

/-- The Gram estimate does not pay a factor for the number of labels. -/
theorem gain_gram (F : Γ → ℂ) {a : ι → ℝ} {φ : ι → AddChar Γ ℂ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ i ξ, 0 ≤ φ i ξ) (ht : ∀ ξ, ∑ i, φ i ξ ≤ 1)
    (c : ι → ζ → ℂ) {D : ℝ} (hc : ∀ i, a i * ∑ z, ‖c i z‖ ^ 2 ≤ D) :
    ∑ x, ∑ z, ‖∑ i, c i z * (a i : ℂ) * piece F φ i x‖ ^ 2 ≤ D * gain F a φ := by
  rw [sum_comm]
  simp_rw [← wave_parseval (fun x => ∑ i, c i _ * (a i : ℂ) * piece F φ i x)]
  rw [← expect_sum_comm, gain, mul_expect]
  apply expect_le_expect
  intro ξ _
  simp only [wave_mixed, norm_mul, mul_pow, ← sum_mul]
  rw [← mul_assoc D]
  exact mul_le_mul_of_nonneg_right (gram_pointwise ha (fun i => hp i ξ) (ht ξ) c hc)
    (sq_nonneg _)

end Qrt2.Fejer

end
end

section

/-! Physical support of all multipliers on one label. -/

open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section

namespace Qrt2.Fejer

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

theorem synth_mul_ne {P Q : AddChar Γ ℂ → ℂ} {x : Γ} (hx : synth (P * Q) x ≠ 0) :
    ∃ y z : Γ, synth P y ≠ 0 ∧ synth Q z ≠ 0 ∧ x = y + z := by
  rw [synth_mul] at hx
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨y, x-y, left_ne_zero_of_mul hy, right_ne_zero_of_mul hy, by abel⟩

theorem synth_prod_ne {ι : Type*} (s : Finset ι) (P : ι → AddChar Γ ℂ → ℂ)
    {x : Γ} (hx : synth (∏ i ∈ s, P i) x ≠ 0) :
    ∃ y : ι → Γ, (∀ i ∈ s, synth (P i) (y i) ≠ 0) ∧ x = ∑ i ∈ s, y i := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
      rw [prod_empty, synth_one] at hx
      have he : x = 0 := by by_contra hn; simp [hn] at hx
      exact ⟨fun _ => 0, by simp, by simp [he]⟩
  | insert i s hi hs =>
      rw [prod_insert hi] at hx
      obtain ⟨a, z, ha, hz, rfl⟩ := synth_mul_ne hx
      obtain ⟨f, hf, rfl⟩ := hs hz
      refine ⟨Function.update f i a, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with h | h
        · subst j
          simpa using ha
        · simpa [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
            using hf j h
      · rw [sum_insert hi, Function.update_self]
        exact congrArg (a + ·) (sum_congr rfl fun j hj =>
          (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) a f).symm)

section One

variable {A J : Type*} [Fintype A] [Zero A] [Fintype J]

omit [Zero A] [Fintype J] in
theorem beam_support {w : A → Γ} {b : J → A → ℂ} {k : J} {x : Γ}
    (hx : synth (beam w b k) x ≠ 0) : ∃ a, x = w a := by
  by_contra! h
  exact hx (synth_circle_support univ w (b k) (fun a _ => (h a).symm))

theorem remnant_support {w : A → Γ} (hw : w 0 = 0) {b : J → A → ℂ} {j : Option J}
    {x : Γ} (hx : synth (remnant w b j) x ≠ 0) :
    ∃ a c, x = w a - w c := by
  cases j with
  | some k =>
      change synth (fun ξ => conj (beam w b k ξ)) x ≠ 0 at hx
      rw [synth_conj] at hx
      obtain ⟨a, ha⟩ := beam_support (w := w) (b := b) (k := k) (x := -x)
        (fun h => hx (by rw [h, map_zero]))
      exact ⟨0, a, by rw [hw, ← ha]; abel⟩
  | none =>
      by_cases hx0 : x = 0
      · exact ⟨0, 0, by rw [hx0, sub_self]⟩
      let P (k : J) := beam w b k * fun ξ => conj (beam w b k ξ)
      have hp : synth (remnant w b none) x = synth 1 x - ∑ k, synth (P k) x := by
        simp only [synth, remnant, sub_mul, one_mul, sum_mul, expect_sub_distrib,
          expect_sum_comm, Pi.one_apply, P, Pi.mul_apply]
      rw [hp, synth_one, ite_eq_right hx0, zero_sub, neg_ne_zero] at hx
      obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨y,z,hy,hz,rfl⟩ := synth_mul_ne (P := beam w b k)
        (Q := fun ξ => conj (beam w b k ξ)) hk
      rw [synth_conj] at hz
      obtain ⟨a,ha⟩ := beam_support hy
      obtain ⟨c,hc⟩ := beam_support (w := w) (b := b) (k := k) (x := -z)
        (fun h => hz (by rw [h, map_zero]))
      exact ⟨a,c, by rw [← ha, ← hc]; abel⟩

end One

section Global

variable {ι : Type*} [Fintype ι]
  {A J : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Zero (A i)] [∀ i, Fintype (J i)]

theorem coef_support {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    {b : ∀ i, J i → A i → ℂ} {l : Label J} {x : Γ} (hx : synth (coef w b l) x ≠ 0) :
    ∃ p q, x = offset w p - offset w q := by
  obtain ⟨y, hy, rfl⟩ := synth_prod_ne univ (fun i => remnant (w i) (b i) (l i)) hx
  choose p q he using fun i => remnant_support (hw i) (hy i (mem_univ _))
  exact ⟨p, q, by simp only [offset, he, sum_sub_distrib]⟩

/-- The source is supported on the original support enlarged by a single difference set. -/
theorem source_support {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    {b : ∀ i, J i → A i → ℂ} {l : Label J} {F : Γ → ℂ} {x : Γ}
    (hx : source w b l F x ≠ 0) :
    ∃ y p q, F y ≠ 0 ∧ x = offset w p - offset w q + y := by
  obtain ⟨z,y,hz,hy,rfl⟩ := synth_mul_ne (P := coef w b l) (Q := wave F) hx
  obtain ⟨p,q,rfl⟩ := coef_support hw hz
  exact ⟨y, p, q, by simpa using hy, rfl⟩

/-- A single shift of the source supports every part of the physical decomposition. -/
theorem part_support {w : ∀ i, A i → Γ} (hw : ∀ i, w i 0 = 0)
    {b : ∀ i, J i → A i → ℂ} {l : Label J} {F : Γ → ℂ} {x : Γ}
    (hx : part w b l F x ≠ 0) :
    ∃ p ∈ words A l, source w b l F (x - offset w p) ≠ 0 := by
  rw [part_eq hw, expect_eq_sum_div_card] at hx
  obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hx).1
  exact ⟨p,hp,right_ne_zero_of_mul h⟩

end Global
end Qrt2.Fejer

end
end

section

/-! Finite randomized tests for finitely many support functionals. -/

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Qrt2.Fejer

variable {I D Y : Type*} [Fintype I]

/-- Finite-dimensional strict separation from the nonpositive orthant,
with a normalized nonnegative normal. -/
theorem positive_strategy {S : Set (I → ℝ)} (hc : IsCompact S)
    (hv : Convex ℝ S) (hn : S.Nonempty) (hs : ∀ x ∈ S, ∃ i, 0 < x i) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ x ∈ S, 0 < ∑ i, p i * x i := by
  have hd : Disjoint (Set.Iic (0 : I → ℝ)) S := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨i,hi⟩ := hs x hx'
    exact hi.not_ge (hx i)
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic (0 : I → ℝ)) isClosed_Iic hv hc hd
  have hu0 : 0 < u := by simpa using hu 0 (Set.mem_Iic.mpr le_rfl)
  let a (i : I) := f (Pi.single i 1)
  have ha (i : I) : 0 ≤ a i := by
    by_contra! hi
    let t := u / a i
    have ht : t < 0 := div_neg_of_pos_of_neg hu0 hi
    have hmem : t • (Pi.single i 1 : I → ℝ) ∈ Set.Iic 0 := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply]
      split <;> simp [ht.le]
    have h := hu _ hmem
    rw [map_smul, smul_eq_mul] at h
    have h' : u / a i * a i < u := h
    exact (div_mul_cancel₀ u hi.ne).not_lt h'
  have he (x : I → ℝ) : f x = ∑ i, a i * x i := by
    calc
      _ = f (∑ i, Pi.single i (x i)) := by rw [univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine sum_congr rfl fun i _ => ?_
        have h : (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 := by
          rw [← Pi.single_smul]
          simp
        rw [h, map_smul, smul_eq_mul, mul_comm]
  have hs' (x : I → ℝ) (hx : x ∈ S) : 0 < ∑ i, a i * x i := by
    rw [← he]
    exact hu0.trans (huv.trans (hv x hx))
  have hp : 0 < ∑ i, a i := by
    refine lt_of_le_of_ne (sum_nonneg (fun i _ => ha i)) ?_
    intro h
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp h.symm
    obtain ⟨x,hx⟩ := hn
    have h' := hs' x hx
    simp [fun i => hzero i (mem_univ i)] at h'
  refine ⟨fun i => a i / ∑ j, a j, fun i => div_nonneg (ha i) hp.le,
    by rw [← sum_div, div_self hp.ne'], ?_⟩
  intro x hx
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_pos (hs' x hx) hp

private def probability (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem probability_compact (I : Type*) [Fintype I] : IsCompact (probability I) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)) ?_ ?_
  · have he : probability I = (⋂ i, {p : I → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp [probability]
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1, fun i => (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2⟩

variable [TopologicalSpace Y] [CompactSpace Y]

/-- Affine combinations can be taken separately for each support functional.
Only the payoffs need to be affine and continuous. -/
theorem finite_strategy [Nonempty Y] [Nonempty I] (F : D → I → Y → ℝ)
    (hc : ∀ d i, Continuous (F d i))
    (ha : ∀ i y z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      ∃ w : Y, ∀ d, F d i w = a * F d i y + b * F d i z)
    (hd : ∀ y : I → Y, ∃ d, ∀ i, 0 < F d i (y i)) :
    ∃ (s : Finset D) (p : s → ℝ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ i y, 0 < ∑ j : s, p j * F j.val i y := by
  let U (d : D) := ⋂ i, {y : I → Y | 0 < F d i (y i)}
  have ho (d : D) : IsOpen (U d) :=
    isOpen_iInter_of_finite (fun i =>
      isOpen_lt continuous_const ((hc d i).comp (continuous_apply i)))
  have hcover : Set.univ ⊆ ⋃ d, U d := by
    intro y _
    obtain ⟨d,he⟩ := hd y
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iInter.mpr he⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  let T := (probability I) ×ˢ (Set.univ : Set (I → Y))
  let mix (q : (I → ℝ) × (I → Y)) (j : s) := ∑ i, q.1 i * F j.val i (q.2 i)
  have hmix : Continuous mix := by
    refine continuous_pi (fun j => continuous_finsetSum _ fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_fst).mul
      ((hc j.val i).comp ((continuous_apply i).comp continuous_snd))
  have hcompact : IsCompact (mix '' T) :=
    ((probability_compact I).prod isCompact_univ).image hmix
  have hvertex (i : I) : (Pi.single i 1 : I → ℝ) ∈ probability I := by
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.single_apply]
      split <;> simp
    · simp [Pi.single_apply]
  have hn : (mix '' T).Nonempty := by
    let i := Classical.arbitrary I
    exact ⟨_,⟨(Pi.single i 1, fun _ => Classical.arbitrary Y), ⟨hvertex i, Set.mem_univ _⟩, rfl⟩⟩
  have hpos : ∀ x ∈ mix '' T, ∃ j, 0 < x j := by
    rintro _ ⟨⟨p,y⟩, ⟨⟨hp,hpt⟩,_⟩,rfl⟩
    obtain ⟨j,hj,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    have hz (i : I) : 0 < F j i (y i) := Set.mem_iInter.mp hy i
    refine ⟨⟨j,hj⟩, sum_pos' (fun i _ => mul_nonneg (hp i) (hz i).le) ?_⟩
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ i, p i ≠ 0 from hpt.trans_ne one_ne_zero)
    exact ⟨i,hi,mul_pos (lt_of_le_of_ne (hp i) (Ne.symm he)) (hz i)⟩
  have hconvex : Convex ℝ (mix '' T) := by
    rintro _ ⟨⟨p,y⟩, ⟨⟨hp,hpt⟩,_⟩,rfl⟩ _ ⟨⟨q,z⟩,⟨⟨hq,hqt⟩,_⟩,rfl⟩ a b h₁ h₂ hab
    let r (i : I) := a * p i + b * q i
    have hr (i : I) : 0 ≤ r i := add_nonneg (mul_nonneg h₁ (hp i)) (mul_nonneg h₂ (hq i))
    have hrt : ∑ i, r i = 1 := by
      change ∑ i, (a * p i + b * q i) = 1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      change ∑ i, p i = 1 at hpt
      change ∑ i, q i = 1 at hqt
      simpa [hpt,hqt] using hab
    have hm (i : I) : ∃ w : Y, ∀ d, r i * F d i w =
        a * (p i * F d i (y i)) + b * (q i * F d i (z i)) := by
      rcases (hr i).eq_or_lt with he | he
      · have hp' : a * p i = 0 := by
          unfold r at he
          linarith [mul_nonneg h₁ (hp i), mul_nonneg h₂ (hq i)]
        have hq' : b * q i = 0 := by
          unfold r at he
          linarith [mul_nonneg h₁ (hp i)]
        exact ⟨y i, fun d => by rw [← he, ← mul_assoc, hp', ← mul_assoc b, hq']; ring⟩
      · obtain ⟨w,hw⟩ := ha i (y i) (z i) (a*p i / r i) (b*q i / r i)
          (div_nonneg (mul_nonneg h₁ (hp i)) he.le)
          (div_nonneg (mul_nonneg h₂ (hq i)) he.le)
          (by rw [← add_div]; exact div_self he.ne')
        refine ⟨w, fun d => ?_⟩
        rw [hw]
        field_simp
    choose w hw using hm
    refine ⟨(r,w), ⟨⟨hr,hrt⟩,Set.mem_univ _⟩, ?_⟩
    funext j
    simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hw i j.val)
  obtain ⟨p,hp,hpt,hs'⟩ := positive_strategy hcompact hconvex hn hpos
  refine ⟨s,p,hp,hpt,fun i y => ?_⟩
  have he := hs' _ (Set.mem_image_of_mem mix
    (show (Pi.single i 1, fun _ => y) ∈ T from ⟨hvertex i,Set.mem_univ _⟩))
  simpa [mix, Pi.single_apply, ite_mul] using he

end Qrt2.Fejer

end
end

section

/-! Low-entropy words on a compact dynamical system. -/

open Finset MeasureTheory Filter
open scoped Classical BigOperators Topology

noncomputable section

namespace Qrt2.Fejer

open Qrt2.Dyn

variable {X A : Type} [MeasurableSpace X] [Fintype A]

/-- A finite distribution is concentrated on its entries of mass at least exp(-s)
when the entropy is small in comparison with s. -/
theorem heavy_table {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    {s ε : ℝ} (hs : 0 < s) (hc : table p ≤ ε * s) :
    ∃ B : Finset A, (B.card : ℝ) ≤ Real.exp s ∧
      (∑ a ∈ B, p a) ≥ 1 - ε := by
  let B := univ.filter fun a => Real.exp (-s) ≤ p a
  have hb : ∑ a ∈ B, p a ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hp a)).trans_eq ht
  refine ⟨B, ?_, ?_⟩
  · have hh : (B.card : ℝ) * Real.exp (-s) ≤ 1 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun a ha => (mem_filter.mp ha).2).trans hb
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at hh
  · have hbound (a : A) :
        (p a - if a ∈ B then p a else 0) * s ≤ Real.negMulLog (p a) := by
      split
      · rw [sub_self, zero_mul]
        exact Real.negMulLog_nonneg (hp _) (table_sum_one hp ht a)
      · rename_i h
        rw [sub_zero]
        rcases (hp a).eq_or_lt with he | he
        · simp [← he]
        have hlt : p a < Real.exp (-s) :=
          lt_of_not_ge fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
        have hl := (Real.log_lt_iff_lt_exp he).mpr hlt
        unfold Real.negMulLog
        nlinarith
    have he := (sum_le_sum (s := univ) fun a _ => hbound a).trans hc
    rw [← sum_mul, sum_sub_distrib, ht, ← sum_filter, filter_mem_eq_inter,
      univ_inter] at he
    linarith [le_of_mul_le_mul_right he hs]

omit [Fintype A] in
theorem mass_event (μ : Measure X) [IsFiniteMeasure μ] {P : X → A}
    (hP : Qrt2.Dyn.Label P) (B : Finset A) :
    μ.real {x | P x ∈ B} = ∑ a ∈ B, mass μ P a := by
  let f (a : A) := {x | P x = a}
  have hd : (B : Set A).PairwiseDisjoint f := by
    intro a _ b _ h
    exact Set.disjoint_left.mpr fun _ ha hb => h ((show _ = a from ha).symm.trans hb)
  have hu : {x | P x ∈ B} = ⋃ a ∈ B, f a := by ext x; simp [f]
  rw [hu, measureReal_biUnion_finset hd (fun a _ => hP a)]
  rfl

theorem heavy_words {μ : Measure X} [IsProbabilityMeasure μ] {S : X → X}
    (hS : MeasurePreserving S μ μ) {P : X → A} (hP : Qrt2.Dyn.Label P)
    (h0 : rate μ S P = 0) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Finset (Fin n → A), (B.card : ℝ) ≤ Real.exp (γ * n) ∧
      μ.real {x | word S P n x ∈ B} ≥ 1 - ε := by
  have h := rate_tendsto hS hP
  rw [h0] at h
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos hε hγ)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hd : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hc := (div_lt_iff₀ hd).mp hn
  rw [mul_assoc] at hc
  have hw := hP.word hS.measurable n
  obtain ⟨B,hB,hb⟩ := heavy_table (mass_nonneg μ (word S P n))
    (by rw [mass_total μ hw, probReal_univ]) (mul_pos hγ hd) hc.le
  exact ⟨B,hB,by rwa [mass_event μ hw]⟩


/-- A support functional only needs a lower bound on the mass of a zero-rate component. -/
def lowComponent (μ : Measure X) (S : X → X) (P : X → A) (d : ℝ) : Prop :=
  0 < d → ∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧
    rate ν S P = 0 ∧ ∀ U : Set X, MeasurableSet U → d * ν.real U ≤ μ.real U

theorem lowComponent.cover {μ : Measure X} {S : X → X} {P : X → A} {d : ℝ}
    (h : lowComponent μ S P d) (hP : Qrt2.Dyn.Label P) (hd : d ≤ 1)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Finset (Fin n → A), (B.card : ℝ) ≤ Real.exp (γ * n) ∧
      d - ε ≤ μ.real {x | word S P n x ∈ B} := by
  by_cases hpos : 0 < d
  · obtain ⟨ν,hν,hS,h0,hdom⟩ := h hpos
    filter_upwards [heavy_words hS hP h0 hγ hε] with n hn
    obtain ⟨B,hB,hb⟩ := hn
    refine ⟨B,hB, ?_⟩
    exact (show d - ε ≤ d * (1 - ε) by nlinarith).trans
      ((mul_le_mul_of_nonneg_left hb hpos.le).trans
        (hdom _ ((hP.word hS.measurable n).event (B : Set (Fin n → A)))))
  · exact Eventually.of_forall fun n =>
      ⟨∅, by simp [(Real.exp_pos _).le],
        (by linarith : d - ε ≤ 0).trans measureReal_nonneg⟩

variable {I : Type} [Fintype I]

/-- A common list of words suffices for any fixed finite family of measures. -/
theorem shared_words (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {S : X → X} {P : X → A} {d : I → ℝ}
    (hc : ∀ i, lowComponent (μ i) S P (d i)) (hP : Qrt2.Dyn.Label P)
    (hd : ∀ i, d i ≤ 1) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Finset (Fin n → A),
      (B.card : ℝ) ≤ Fintype.card I * Real.exp (γ * n) ∧
      ∀ i, d i - ε ≤ (μ i).real {x | word S P n x ∈ B} := by
  filter_upwards [eventually_all.mpr (fun i => (hc i).cover hP (hd i) hγ hε)] with n hn
  choose B hB hb using hn
  refine ⟨univ.biUnion B, ?_, fun i => (hb i).trans ?_⟩
  · have h := card_biUnion_le (s := univ) (t := B)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum (s := univ) fun i _ => hB i).trans (by simp)
  · exact measureReal_mono (fun x hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)

/-- An alphabet of local frequencies. Each word need only occupy a bounded number of them. -/
def captures {K : Type} [Fintype K] (q : K → X → ℝ) (B : X → A)
    (C ε : ℝ) : Prop :=
  ∀ a : A, ∃ U : Finset K, (U.card : ℝ) ≤ C ∧
    ∀ x, B x = a → 1 - ε ≤ ∑ j ∈ U, q j x

omit [Fintype A] [MeasurableSpace X] in
theorem captures.collect {K : Type} [Fintype K] {q : K → X → ℝ} {P : X → A}
    {C ε : ℝ} (h : captures q P C ε) (hp : ∀ j x, 0 ≤ q j x) (B : Finset A) :
    ∃ U : Finset K, (U.card : ℝ) ≤ B.card * C ∧
      ∀ x, P x ∈ B → 1 - ε ≤ ∑ j ∈ U, q j x := by
  choose W hW hw using h
  refine ⟨B.biUnion W, ?_, ?_⟩
  · have hcard := card_biUnion_le (s := B) (t := W)
    refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum (s := B) fun i _ => hW i).trans (by simp)
  · intro x hx
    exact (hw (P x) x rfl).trans (sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_biUnion.mpr ⟨P x,hx,hj⟩) (fun j _ _ => hp j x))



theorem detect_integral {μ : Measure X} [IsProbabilityMeasure μ]
    {U : Set X} (hU : MeasurableSet U) {D : X → ℝ} (hi : Integrable D μ) (hp : ∀ x, 0 ≤ D x)
    {d ε : ℝ} (hε : 0 ≤ ε) (hm : d - ε ≤ μ.real U)
    (hh : ∀ x ∈ U, 1 - ε ≤ D x) : d - 2 * ε ≤ ∫ x, D x ∂μ := by
  have hb : U.indicator (fun _ => 1 - ε) ≤ D := by
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using hh x hx
    · simpa [hx] using hp x
  have h₀ := integral_mono ((integrable_const _).indicator hU) hi hb
  rw [integral_indicator_const _ hU, smul_eq_mul] at h₀
  nlinarith [show μ.real U ≤ 1 from measureReal_le_one]

theorem shared_detector (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {S : X → X} (hs : Measurable S) {P : X → A} {d : I → ℝ}
    (hc : ∀ i, lowComponent (μ i) S P (d i)) (hP : Qrt2.Dyn.Label P)
    (hd : ∀ i, d i ≤ 1) {γ ε C : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hC : 0 ≤ C)
    {K : ℕ → Type} [∀ n, Fintype (K n)] (q : ∀ n, K n → X → ℝ)
    (hp : ∀ n j x, 0 ≤ q n j x) (hi : ∀ n j i, Integrable (q n j) (μ i))
    (hcap : ∀ᶠ n in atTop, captures (q n) (word S P n) C ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Finset (K n), (U.card : ℝ) + 1 ≤ Real.exp (γ * n) ∧
      ∀ i, d i - 2 * ε ≤ ∫ x, ∑ j ∈ U, q n j x ∂(μ i) := by
  have hg := half_pos hγ
  have hl := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hg)
  filter_upwards [shared_words μ hc hP hd hg hε, hcap,
    hl.eventually (eventually_ge_atTop ((Fintype.card I : ℝ) * C + 1))] with n hn ht he
  obtain ⟨B,hB,hb⟩ := hn
  obtain ⟨U,hU,hu⟩ := ht.collect (hp n) B
  refine ⟨U, ?_, fun i => detect_integral ((hP.word hs n).event (B : Set (Fin n → A)))
    (integrable_finsetSum _ (fun j _ => hi n j i))
    (fun x => sum_nonneg fun j _ => hp n j x) hε.le (hb i) (fun x hx => hu x hx)⟩
  have hE : (Fintype.card I : ℝ) * C + 1 ≤ Real.exp (γ / 2 * n) := he
  have h₁ : 1 ≤ Real.exp (γ / 2 * n) := Real.one_le_exp (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hB hC
  have h₃ := mul_le_mul_of_nonneg_right hE (Real.exp_pos (γ / 2 * n)).le
  rw [← Real.exp_add, show γ / 2 * n + γ / 2 * n = γ * n by ring] at h₃
  linarith


end Qrt2.Fejer

end
end

section

/-! Uniform finite selection of zero-entropy detectors for convex costs. -/

open Finset MeasureTheory Filter
open scoped Classical BigOperators Topology

noncomputable section

namespace Qrt2.Fejer

variable {X Y A I : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
  [Fintype A] [Fintype I] [Nonempty I] {K : ℕ → Type} [∀ n, Fintype (K n)]

/-- An allowed block size and selection of local frequencies. -/
def Choice (K : ℕ → Type) (N : ℕ) (γ : ℝ) :=
  {d : Σ n, Finset (K n) // N ≤ d.1 ∧ (d.2.card : ℝ) + 1 ≤ Real.exp (γ * d.1)}

variable {N : ℕ} {γ : ℝ}

def Choice.length (d : Choice K N γ) : ℕ := d.val.1

def Choice.keep (d : Choice K N γ) : Finset (K d.length) := d.val.2

def Choice.test (d : Choice K N γ) (q : ∀ n, K n → X → ℝ) (x : X) : ℝ :=
  ∑ j ∈ d.keep, q d.length j x

omit [∀ n, Fintype (K n)] in
theorem Choice.length_ge (d : Choice K N γ) : N ≤ d.length := d.property.1

omit [∀ n, Fintype (K n)] in
theorem Choice.size (d : Choice K N γ) :
    (d.keep.card : ℝ) + 1 ≤ Real.exp (γ * d.length) := d.property.2

omit [CompactSpace X] [OpensMeasurableSpace X] [MeasurableSpace X] [∀ n, Fintype (K n)] in
theorem Choice.test_cont (d : Choice K N γ) {q : ∀ n, K n → X → ℝ}
    (hq : ∀ n j, Continuous (q n j)) : Continuous (d.test q) :=
  continuous_finsetSum _ fun j _ => hq _ j

omit [CompactSpace X] [OpensMeasurableSpace X] [MeasurableSpace X] [TopologicalSpace X] in
theorem Choice.test_bounds (d : Choice K N γ) {q : ∀ n, K n → X → ℝ}
    (hp : ∀ n j x, 0 ≤ q n j x) (ht : ∀ n x, ∑ j, q n j x ≤ 1) (x : X) :
    0 ≤ d.test q x ∧ d.test q x ≤ 1 :=
  ⟨sum_nonneg fun _ _ => hp _ _ _,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hp _ _ _)).trans (ht _ _)⟩

/-- Support functionals can be mixed together with their projected probability measures.
The pointwise supremum itself need not be affine. -/
def Compatible (μ : Y → ProbabilityMeasure X) (f : Y → ℝ) : Prop :=
  ∀ y z : Y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    ∃ w : Y, f w = a * f y + b * f z ∧
      (μ w : Measure X) = ENNReal.ofReal a • (μ y : Measure X) +
        ENNReal.ofReal b • (μ z : Measure X)

theorem uniform_detector {μ : Y → ProbabilityMeasure X} (hμ : Continuous μ)
    {S : X → X} (hs : Measurable S) {P : X → A} (hP : Qrt2.Dyn.Label P)
    {d : I → Y → ℝ} (hd : ∀ i y, d i y ≤ 1) (hc : ∀ i, Continuous (d i))
    (hmix : ∀ i, Compatible μ (d i))
    (hl : ∀ i y, lowComponent (μ y) S P (d i y))
    (N : ℕ) {ε C : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hC : 0 ≤ C)
    {q : ∀ n, K n → X → ℝ} (hq : ∀ n j, Continuous (q n j)) (hp : ∀ n j x, 0 ≤ q n j x)
    (hcap : ∀ᶠ n in atTop, captures (q n) (Qrt2.Dyn.word S P n) C ε) :
    ∃ (s : Finset (Choice K N γ)) (p : s → ℝ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ i y, d i y - 3 * ε < ∑ j : s, p j * ∫ x, j.val.test q x ∂(μ y) := by
  let F (u : Choice K N γ) (i : I) (y : Y) :=
    (∫ x, u.test q x ∂(μ y)) - d i y + 3 * ε
  have hct (u : Choice K N γ) (i : I) : Continuous (F u i) := by
    have h := ProbabilityMeasure.continuous_integral_continuousMap
      (ContinuousMap.mk (u.test q) (u.test_cont hq))
    exact ((h.comp hμ).sub (hc i)).add continuous_const
  have hm (i : I) (y z : Y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      ∃ w : Y, ∀ u, F u i w = a * F u i y + b * F u i z := by
    obtain ⟨w,hw,hν⟩ := hmix i y z a b ha hb hab
    refine ⟨w, fun u => ?_⟩
    have hg (v : Y) : Integrable (u.test q) (μ v) :=
      (u.test_cont hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold F
    rw [hw, hν, integral_add_measure
      ((hg y).smul_measure ENNReal.ofReal_ne_top) ((hg z).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    linear_combination -3 * ε * hab
  have hcommon (y : I → Y) : ∃ u, ∀ i, 0 < F u i (y i) := by
    have h := shared_detector (fun i => (μ (y i) : Measure X)) hs
      (fun i => hl i (y i)) hP (fun i => hd _ _) hγ hε hC q hp
      (fun n j _ => (hq n j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hcap
    obtain ⟨n,hn,hN⟩ := (h.and (eventually_ge_atTop N)).exists
    obtain ⟨U,hU,hu⟩ := hn
    refine ⟨⟨⟨n,U⟩,hN,hU⟩, fun i => ?_⟩
    change 0 < (∫ x, ∑ j ∈ U, q n j x ∂(μ (y i))) - d i (y i) + 3 * ε
    linarith only [hu i,hε]
  obtain ⟨s,p,hp',ht,h⟩ := finite_strategy F hct hm hcommon
  refine ⟨s,p,hp',ht, fun i y => ?_⟩
  have he := h i y
  simp only [F, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ht, one_mul] at he
  linarith only [he]


omit [CompactSpace X] [OpensMeasurableSpace X] [TopologicalSpace X] in
/-- If a score is bounded by the weight of a zero-entropy component, every smaller score is too. -/
theorem lowComponent.mono {μ : Measure X} {S : X → X} {P : X → A}
    {d d' : ℝ} (h : lowComponent μ S P d) (hd : d' ≤ d) : lowComponent μ S P d' := by
  intro hd'
  obtain ⟨ν,hν,hs,hz,he⟩ := h (lt_of_lt_of_le hd' hd)
  exact ⟨ν,hν,hs,hz,fun U hu =>
    (mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans (he U hu)⟩

/-- A continuous cost admitting affine lower supports can use a single randomized detector.
The support functionals can be chosen after the point of support. -/
theorem convex_detector {μ : Y → ProbabilityMeasure X} (hμ : Continuous μ)
    {S : X → X} (hs : Measurable S) {P : X → A} (hP : Qrt2.Dyn.Label P)
    {h : Y → ℝ} (hh : Continuous h) (hb : ∀ y, h y ≤ 1)
    (hl : ∀ y, lowComponent (μ y) S P (h y))
    (N : ℕ) {ε C : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsup : ∀ y, ∃ f : Y → ℝ, Continuous f ∧ Compatible μ f ∧
      (∀ z, f z ≤ h z) ∧ h y < f y + ε)
    {q : ∀ n, K n → X → ℝ} (hq : ∀ n j, Continuous (q n j)) (hp : ∀ n j x, 0 ≤ q n j x)
    (hcap : ∀ᶠ n in atTop, captures (q n) (Qrt2.Dyn.word S P n) C ε) :
    ∃ (s : Finset (Choice K N γ)) (p : s → ℝ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ y, h y - 4 * ε < ∑ j : s, p j * ∫ x, j.val.test q x ∂(μ y) := by
  choose f hf hmix hf' he using hsup
  let U (y : Y) := {z : Y | h z < f y z + ε}
  have ho (y : Y) : IsOpen (U y) := isOpen_lt hh ((hf y).add continuous_const)
  have hcover : Set.univ ⊆ ⋃ y, U y := fun y _ => Set.mem_iUnion.mpr ⟨y,he y⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  have hn : Nonempty t := by
    obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (Classical.arbitrary Y)))
    exact ⟨⟨i,hi⟩⟩
  obtain ⟨s,p,hp',hs',h⟩ := uniform_detector (d := fun i : t => f i.val) hμ hs hP
    (fun i y => (hf' _ _).trans (hb y)) (fun _ => hf _) (fun _ => hmix _)
    (fun _ y => (hl y).mono (hf' _ y)) N hγ hε hC hq hp hcap
  refine ⟨s,p,hp',hs',fun y => ?_⟩
  obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  change _ < f i y + ε at hy
  have h' := h ⟨i,hi⟩ y
  dsimp only at h'
  linarith only [hy,h']

end Qrt2.Fejer

end
end

section

/-! Tensor product detection, from words to exact local averages. -/

open Finset MeasureTheory Filter
open scoped Classical BigOperators Topology

noncomputable section
namespace Qrt2.Fejer

abbrev Node (m : ℕ) := Fin 4 → ZMod m

variable {m : ℕ} [NeZero m]

/-- The three-dimensional cube of displacements in a finite physical group. -/
def cube {Γ : Type*} [AddCommGroup Γ] (v : Fin 4 → Γ) (x : Node m) : Γ :=
  ∑ i, (x i).val • v i

def rootPhase (j x : Node m) : ℂ :=
  ∏ i, ZMod.stdAddChar (j i * x i)

theorem rootPhase_norm (j x : Node m) : ‖rootPhase j x‖ = 1 := by
  simp [rootPhase, norm_prod, AddChar.norm_apply]

variable {Γ : Type*} [AddCommGroup Γ]

omit [NeZero m] in
@[simp] theorem cube_zero (v : Fin 4 → Γ) : cube v (0 : Node m) = 0 := by
  simp [cube]

omit [NeZero m] in
theorem cube_apply (v : Fin 4 → Γ) (x : Node m) (ξ : AddChar Γ ℂ) :
    ξ (cube v x) = ∏ i, (ξ (v i)) ^ (x i).val := by
  unfold cube
  induction (univ : Finset (Fin 4)) using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
      rw [sum_insert hi, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hs,
        prod_insert hi]

theorem cube_beam (v : Fin 4 → Γ) (j : Node m) (ξ : AddChar Γ ℂ) :
    beam (cube v) rootPhase j ξ = ∏ i, pulse (ξ (v i)) (j i) := by
  simp only [beam, circle, rootPhase, pulse, expect_eq_sum_div_card, card_univ, Node,
    Fintype.card_pi, Nat.cast_prod, prod_div_distrib, cube_apply, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem cube_weight (v : Fin 4 → Γ) (j : Node m) (ξ : AddChar Γ ℂ) :
    ‖beam (cube v) rootPhase j ξ‖ ^ 2 = prism (fun i => ξ (v i)) j := by
  rw [cube_beam, norm_prod, ← prod_pow, prism]

theorem cube_detect (v : Fin 4 → Γ) (B : Finset (Node m)) (ξ : AddChar Γ ℂ) :
    detect (cube v) (fun j : B => rootPhase j.val) ξ =
      ∑ j ∈ B, prism (fun i => ξ (v i)) j := by
  rw [detect, Finset.sum_subtype B (p := fun j => j ∈ B) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun j _ => ?_
  exact cube_weight v j.val ξ

section Tests

variable {X A Y : Type} {M : ℕ → ℕ} [∀ n, NeZero (M n)]

/-- The probability of each Fourier cell in the three-dimensional detector. -/
def gridTest (M : ℕ → ℕ) [∀ n, NeZero (M n)]
    (v : ℕ → Fin 4 → X → ℂ) (n : ℕ) (j : Node (M n)) (x : X) : ℝ :=
  prism (fun i => v n i x) j

theorem gridTest_nonneg (v : ℕ → Fin 4 → X → ℂ) (n : ℕ) (j : Node (M n)) (x : X) :
    0 ≤ gridTest M v n j x := by
  unfold gridTest prism
  exact prod_nonneg fun _ _ => sq_nonneg _

theorem gridTest_sum {v : ℕ → Fin 4 → X → ℂ} (hv : ∀ n i x, ‖v n i x‖ = 1)
    (n : ℕ) (x : X) : ∑ j, gridTest M v n j x = 1 :=
  prism_sum (fun i => hv n i x)

theorem gridTest_cont [TopologicalSpace X] {v : ℕ → Fin 4 → X → ℂ}
    (hv : ∀ n i, Continuous (v n i)) (n : ℕ) (j : Node (M n)) :
    Continuous (gridTest M v n j) := by
  unfold gridTest prism pulse
  simp only [expect_eq_sum_div_card]
  exact continuous_finsetProd _ fun i _ =>
    ((continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((hv n i).pow _)).div_const _).norm.pow _

/-- One list of bounded size suffices for all points giving the same word.
The mesh size M may grow arbitrarily quickly with the word length. -/
theorem grid_capture {v : ℕ → Fin 4 → X → ℂ} (hv : ∀ n i x, ‖v n i x‖ = 1)
    {ε C : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {S : X → X} {P : X → A}
    (hclose : ∀ᶠ n in atTop, ∀ x y,
      Qrt2.Dyn.word S P n x = Qrt2.Dyn.word S P n y →
      ∀ i, M n * ‖v n i x - v n i y‖ ≤ C) :
    ∃ R : ℕ, ∀ᶠ n in atTop, captures (gridTest M v n) (Qrt2.Dyn.word S P n) R ε := by
  obtain ⟨R,hR⟩ := prism_capture (C := C) hε hε'
  refine ⟨R, ?_⟩
  filter_upwards [hclose] with n hn a
  by_cases h : ∃ x, Qrt2.Dyn.word S P n x = a
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨U,hU,hu⟩ := hR (M n) (fun i => v n i x) (fun i => hv n i x)
    exact ⟨U,by exact_mod_cast hU,fun y hy =>
      hu (fun i => v n i y) (fun i => hv n i y) (hn y x hy)⟩
  · exact ⟨∅, by simp, fun x hx => False.elim (h ⟨x,hx⟩)⟩

variable [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype A]

/-- Selection of a single random experiment for each prescribed convex cost. -/
theorem grid_detector {μ : Y → ProbabilityMeasure X} (hμ : Continuous μ)
    {S : X → X} (hs : Measurable S) {P : X → A} (hP : Qrt2.Dyn.Label P)
    {h : Y → ℝ} (hh : Continuous h) (hb : ∀ y, h y ≤ 1)
    (hl : ∀ y, lowComponent (μ y) S P (h y))
    (N : ℕ) {ε γ C : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsup : ∀ y, ∃ f : Y → ℝ, Continuous f ∧ Compatible μ f ∧
      (∀ z, f z ≤ h z) ∧ h y < f y + ε)
    {v : ℕ → Fin 4 → X → ℂ} (hc : ∀ n i, Continuous (v n i))
    (hv : ∀ n i x, ‖v n i x‖ = 1)
    (hclose : ∀ᶠ n in atTop, ∀ x y,
      Qrt2.Dyn.word S P n x = Qrt2.Dyn.word S P n y →
      ∀ i, M n * ‖v n i x - v n i y‖ ≤ C) :
    ∃ (s : Finset (Choice (fun n => Node (M n)) N γ)) (p : s → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ y, h y - 4 * ε < ∑ j : s, p j * ∫ x, j.val.test (gridTest M v) x ∂(μ y) := by
  obtain ⟨R,hR⟩ := grid_capture hv hε hε' hclose
  exact convex_detector hμ hs hP hh hb hl N hγ hε (Nat.cast_nonneg R) hsup
    (gridTest_cont hc) (gridTest_nonneg v) hR

end Tests
end Qrt2.Fejer

end
end

section

/-! Detection on a diagonal action with one chosen expanding coordinate. -/

open Finset MeasureTheory Filter Qrt2.Dyn
open scoped Classical BigOperators Topology

noncomputable section
namespace Qrt2.Fejer

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X] [MeasurableSpace X]
  {M : Model G X} {ν : Measure X} {g : G}

/-- Only the first and last letter are needed. A unit used in the
opposite direction can expand two places at once. -/
def Envelope (M : Model G X) (g u : G) (n m : ℕ) (B : ℝ) : Prop :=
  (∀ j : Axis, (m : ℝ) * |M.α u j| ≤ B * max 1 (|M.α g j| ^ n)) ∧
  (m : ℝ) * ‖(M.phase u).2‖ ≤ B * max 1 (‖(M.phase g).2‖ ^ n)

lemma by_ends {m B r t u D : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ B)
    (h : m * t ≤ B * max 1 r) (hu : 0 ≤ u) (h0 : u ≤ D) (h1 : r * u ≤ D) :
    m * (t * u) ≤ B * D := by
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h hu).trans ?_
  rw [mul_assoc, max_mul_of_nonneg _ _ hu, one_mul]
  exact mul_le_mul_of_nonneg_left (max_le h0 h1) hb

theorem word_bound {H : M.Grid ν} (hf : H.Fine g)
    {n : ℕ} {x y : X} (hx : word (M.op g) H.tag (n+1) x = word (M.op g) H.tag (n+1) y)
    {B : ℝ} (hb : 0 ≤ B) {m : ℕ} [NeZero m] {u : G}
    (hu : Envelope M g u n m B) :
    m * ‖M.phase u * H.lift x - M.phase u * H.lift y‖ ≤ B * H.D := by
  have h0 : H.tag x = H.tag y := by
    simpa only [Function.comp_apply, Function.iterate_zero_apply] using
      word_reads (M.op g) H.tag (Nat.zero_lt_succ n) hx
  have h₁ := word_reads (M.op g) H.tag (Nat.lt_succ_self n) hx
  have hd := H.diam _ _ h0
  have he : ‖M.phase (g^n) * (H.lift x - H.lift y)‖ ≤ H.D := by
    rw [← H.unroll hf n hx]
    exact H.diam _ _ h₁
  have hp : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hD := H.Dpos
  rw [← mul_sub, mul_comm (m : ℝ), ← le_div_iff₀ hp,Prod.norm_def,max_le_iff]
  let v := H.lift x - H.lift y
  rw [map_pow] at he
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [le_div_iff₀ hp,mul_comm _ (m : ℝ)]
    change m * ‖M.α u j * v.1 j‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (M.α u j)]
    apply by_ends hp.le hb (hu.1 j) (norm_nonneg _) ((norm_le_pi_norm v.1 j).trans
      ((norm_fst_le _).trans hd))
    have hx' := (norm_le_pi_norm _ j).trans ((norm_fst_le _).trans he)
    change ‖M.α g j ^ n * v.1 j‖ ≤ H.D at hx'
    rwa [norm_mul,norm_pow,Real.norm_eq_abs (M.α g j)] at hx'
  · rw [le_div_iff₀ hp,mul_comm _ (m : ℝ)]
    change m * ‖(M.phase u).2 * v.2‖ ≤ _
    rw [norm_mul]
    apply by_ends hp.le hb hu.2 (norm_nonneg _) ((norm_snd_le _).trans hd)
    have hx' := (norm_snd_le _).trans he
    change ‖(M.phase g).2 ^ n * v.2‖ ≤ H.D at hx'
    rwa [norm_mul,norm_pow] at hx'


def aligned (M : Model G X) (u : ℕ → G) (V : Fin 4 → X → ℂ) (n : ℕ) (j : Fin 4) (x : X) :
    ℂ := V j (M.op (u n) x)

variable {m : ℕ → ℕ} [∀ n, NeZero (m n)] {u : ℕ → G} {V : Fin 4 → X → ℂ}

/-- A coordinate Lipschitz estimate in the real cover suffices for word detection. -/
theorem aligned_close {H : M.Grid ν} (hf : H.Fine g)
    {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hu : ∀ᶠ n : ℕ in atTop, Envelope M g (u n) (n-1) (m n) B)
    (hc : ∀ j a b, ‖V j (M.π a) - V j (M.π b)‖ ≤ K * ‖a-b‖) :
    ∀ᶠ n in atTop, ∀ x y, word (M.op g) H.tag n x = word (M.op g) H.tag n y →
      ∀ j, (m n : ℝ) * ‖aligned M u V n j x - aligned M u V n j y‖ ≤ K * (B * H.D) := by
  filter_upwards [hu, eventually_gt_atTop 0] with n hn hn' x y hxy j
  cases n with
  | zero => omega
  | succ n =>
      have hw := word_bound hf hxy hb hn
      have hc' := hc j (M.phase (u (n+1)) * H.lift x) (M.phase (u (n+1)) * H.lift y)
      rw [M.equiv, M.equiv, H.proj, H.proj] at hc'
      exact (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)).trans
        ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hw hk))

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
  [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]

/-- Uniform randomized detector with a fixed supply of low-entropy components.
All tests use one direction and a balanced cube at each allowed length. -/
theorem rank_detector {μ : Y → ProbabilityMeasure X} (hμ : Continuous μ)
    {h : Y → ℝ} (hh : Continuous h) (hle : ∀ y, h y ≤ 1)
    (hl : ∀ y, ∀ {A : Type} [Fintype A] {P : X → A}, Qrt2.Dyn.Label P →
      lowComponent (μ y) (M.op g) P (h y))
    (N : ℕ) {ε γ B K : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsup : ∀ y, ∃ f : Y → ℝ, Continuous f ∧ Compatible μ f ∧
      (∀ z, f z ≤ h z) ∧ h y < f y + ε)
    (hc : ∀ j, Continuous (V j)) (hv : ∀ j x, ‖V j x‖ = 1)
    (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hu : ∀ᶠ n : ℕ in atTop, Envelope M g (u n) (n-1) (m n) B)
    (hV : ∀ j a b, ‖V j (M.π a) - V j (M.π b)‖ ≤ K * ‖a-b‖) :
    ∃ (s : Finset (Choice (fun n => Node (m n)) N γ)) (p : s → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ y, h y - 4 * ε <
        ∑ j : s, p j * ∫ x, j.val.test (gridTest m (aligned M u V)) x ∂(μ y) := by
  let y := Classical.arbitrary Y
  obtain ⟨H,hf⟩ := Model.Grid.fine_exists M (μ y) g
  exact grid_detector hμ (M.op g).continuous.measurable H.label hh hle
    (fun z => hl z H.label) N hγ hε hε' hsup
    (fun n j => (hc j).comp (M.op (u n)).continuous)
    (fun _ j _ => hv j _) (aligned_close hf hb hk hu hV)

end Qrt2.Fejer

end
end

section

/-! Balanced boxes for a unit with a single expanding place. -/

noncomputable section
open Finset Filter Qrt2.Dyn
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


def span (ℓ : ℝ) (n : ℕ) : ℝ := ((n - 1 : ℕ) : ℝ) * ℓ

def mesh (ℓ : ℝ) (n : ℕ) : ℕ := max 1 ⌊Real.exp (span ℓ n / 4)⌋₊

instance mesh_ne (ℓ : ℝ) (n : ℕ) : NeZero (mesh ℓ n) :=
  ⟨ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩

def meshScore (ℓ : ℝ) (n : ℕ) : ℝ := Real.log (Fintype.card (Node (mesh ℓ n)) : ℝ)

theorem mesh_upper {ℓ : ℝ} (hl : 0 ≤ ℓ) (n : ℕ) :
    (mesh ℓ n : ℝ) ≤ Real.exp (span ℓ n / 4) := by
  unfold mesh
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp_iff.mpr (by unfold span; positivity))
    (Nat.floor_le (Real.exp_pos _).le)

theorem mesh_lower (ℓ : ℝ) (n : ℕ) :
    Real.exp (span ℓ n / 4) ≤ 2 * (mesh ℓ n : ℝ) := by
  let x := Real.exp (span ℓ n / 4)
  have hm : (1 : ℝ) ≤ (mesh ℓ n : ℝ) := by
    exact_mod_cast (show 1 ≤ mesh ℓ n from le_max_left _ _)
  have hf : (⌊x⌋₊ : ℝ) ≤ (mesh ℓ n : ℝ) := by
    exact_mod_cast (show ⌊x⌋₊ ≤ mesh ℓ n from le_max_right _ _)
  change x ≤ _
  linarith [Nat.lt_floor_add_one x]

theorem meshScore_eq (ℓ : ℝ) (n : ℕ) :
    meshScore ℓ n = 4 * Real.log (mesh ℓ n : ℝ) := by
  change Real.log (Fintype.card (Fin 4 → ZMod (mesh ℓ n)) : ℝ) = _
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow]
  norm_num

theorem meshScore_nonneg (ℓ : ℝ) (n : ℕ) : 0 ≤ meshScore ℓ n := by
  rw [meshScore_eq]
  have hm : (1 : ℝ) ≤ (mesh ℓ n : ℝ) := by
    exact_mod_cast (show 1 ≤ mesh ℓ n from le_max_left _ _)
  exact mul_nonneg (by norm_num) (Real.log_nonneg hm)

theorem meshScore_upper {ℓ : ℝ} (hl : 0 ≤ ℓ) (n : ℕ) :
    meshScore ℓ n ≤ (n : ℝ) * ℓ := by
  have hm : (0 : ℝ) < (mesh ℓ n : ℝ) := by exact_mod_cast NeZero.pos _
  have h := (Real.log_le_iff_le_exp hm).mpr (mesh_upper hl n)
  rw [meshScore_eq]
  refine le_trans (b := span ℓ n) (by linarith) ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hl

theorem meshScore_lower {ℓ : ℝ} (hl : 0 ≤ ℓ) (n : ℕ) :
    (n : ℝ) * ℓ - (ℓ + 4 * Real.log 2) ≤ meshScore ℓ n := by
  have hm : (0 : ℝ) < (mesh ℓ n : ℝ) := by exact_mod_cast NeZero.pos _
  have h := (Real.le_log_iff_exp_le (by positivity)).mpr (mesh_lower ℓ n)
  rw [Real.log_mul (by norm_num) hm.ne'] at h
  have hp : (n : ℝ) * ℓ ≤ span ℓ n + ℓ := by
    have h1 : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ n-1+1 by omega)
    simpa [span, add_mul] using mul_le_mul_of_nonneg_right h1 hl
  rw [meshScore_eq]
  linarith

end Qrt2.Fejer

end
end

namespace Qrt2.Rank
abbrev Axis := Fin 3
abbrev Space := Axis → ℝ
end Qrt2.Rank

noncomputable section
open Finset Qrt2.Rank
namespace Qrt2.Fejer

def wt (i : Axis) : ℝ := if i = 2 then 2 else 1

def axisBox (i : Axis) (t : ℝ) (j : Axis) : ℝ := (if j = i then t else 0) - wt j * (t/4)

theorem axisBox_sum (i : Axis) (t : ℝ) : ∑ j, axisBox i t j = 0 := by
  simp [axisBox, sum_sub_distrib]
  simp [Fin.sum_univ_three, wt]
  ring

theorem mesh_balance {ℓ B : ℝ} (hl : 0 ≤ ℓ) (_hb : 0 ≤ B)
    {i : Axis} {n : ℕ} {a : Space}
    (ha : ∀ j, |a j| ≤ B * Real.exp (axisBox i (span ℓ n) j)) (j : Axis) :
    (mesh ℓ n : ℝ) ^ (if j = 2 then 2 else 1 : ℕ) * |a j| ≤
      B * (if j = i then Real.exp ℓ ^ (n-1) else 1) := by
  have h : (mesh ℓ n : ℝ) ^ (if j = 2 then 2 else 1 : ℕ) ≤ Real.exp (wt j * (span ℓ n/4)) := by
    have he := mesh_upper hl n
    unfold wt
    split
    · rw [two_mul,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) he _
    · simpa using he
  calc
    _ ≤ Real.exp (wt j * (span ℓ n/4)) * (B * Real.exp (axisBox i (span ℓ n) j)) :=
      mul_le_mul h (ha j) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ←Real.exp_add, axisBox, add_sub_cancel]
      split <;> simp [span, Real.exp_nat_mul]

end Qrt2.Fejer
end
