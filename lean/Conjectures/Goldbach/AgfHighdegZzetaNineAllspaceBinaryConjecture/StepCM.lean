import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.AxisCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from TransferGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Numerical choices for the charged inverse. Prices and bias use
Seven's exponents 2.6 and −0.45. The step cost here also covers masks
acting on arbitrary internal coordinates. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
open Real (exp exp_add exp_log exp_pos exp_le_exp log)
variable {P : Type*} {F : P → Type*} [Fintype P] [∀ p, Fintype (F p)]
  {L a S r c : ℝ} {B N : ℕ}

namespace Scale

lemma positive (h : Scale F L a S r c) : 0 < L := by linarith only [h.large]

lemma log_lower (h : Scale F L a S r c) : 1 ≤ log L := by
  rw [← exp_le_exp,exp_log h.positive]
  linarith only [Real.exp_one_lt_three,h.large]

lemma base (h : Scale F L a S r c) : 1000 ≤ a := by linarith only [h.large,h.first]

lemma base_nonneg (h : Scale F L a S r c) : 0 ≤ a := by linarith only [h.base]

lemma cap_nonneg (h : Scale F L a S r c) : 0 ≤ S := by linarith only [h.small,h.log_lower]

lemma cap_le (h : Scale F L a S r c) : S ≤ 0.01*a := by linarith only [h.cut,h.base]

lemma mass_le (h : Scale F L a S r c) : sieveB F ≤ 0.005*a := by linarith only [h.mass]

lemma exp_le (h : Scale F L a S r c) : L ≤ exp S := by
  conv_lhs => rw [← exp_log h.positive]
  exact exp_le_exp.mpr (by linarith only [h.log_lower,h.small])

lemma penalty_exp (h : Scale F L a S r c) : c ≤ exp (32 * log L) := by
  apply h.penalty_le.trans
  rw [← exp_log h.positive]
  rw [Real.log_exp,← Real.exp_nat_mul]
  norm_num

lemma penalty_exp_cap (h : Scale F L a S r c) : c ≤ exp S :=
  h.penalty_exp.trans (exp_le_exp.mpr (by linarith only [h.log_lower,h.small]))

lemma cap_penalty (h : Scale F L a S r c) : c ≤ exp (0.005*a) :=
  h.penalty_exp_cap.trans (exp_le_exp.mpr (by linarith only [h.cut,h.base]))

lemma box_pos (h : Scale F L a S r c) (hL : L = 3*log B) : 0 < (B : ℝ) := by
  by_contra! he
  have h0 := le_antisymm he (Nat.cast_nonneg _)
  rw [h0,Real.log_zero,mul_zero] at hL
  exact (ne_of_gt h.positive) hL

lemma card_le (h : Scale F L a S r c) {J : Finset P} (hJ : J ∈ chargeSet F a) :
    (J.card:ℝ) ≤ L := by
  have hm (p) : 1 ≤ charge F p := by linarith only [(h.charges p).1,h.log_lower]
  have hh := sum_le_sum (s := J) fun p _ => hm p
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (((mem_chargeSet F _ _).mp hJ).trans (by linarith only [h.last,h.large]))

variable [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)]

lemma size (h : Scale F L a S r c) : (Fintype.card P:ℝ) ≤ exp (2*S) := by
  apply (moduli_count F fun p => (h.charges p).2).trans
  rw [two_mul,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact le_trans (by linarith only [h.mass,h.last,h.large] : sieveB F ≤ L) h.exp_le

omit [∀ p, Nontrivial (F p)] in
lemma estimate (h : Scale F L a S r c) :
    Estimate F a c (gramBias F) (exp (-40*log L)) (exp (-2*log L)) (exp (-10*log L)) := by
  have hl := h.positive
  have hnum : (12:ℝ) ≤ L := by linarith only [h.large]
  have hnum' : (4:ℝ) ≤ L := by linarith only [h.large]
  refine ⟨h.penalty,fun _ => (exp_pos _).le,?_,(exp_pos _).le,?_,?_,?_,exp_pos _,?_,?_,?_⟩
  · intro p
    rw [gramBias,Real.exp_le_one_iff]
    linarith only [charge_nonneg F p]
  · intro p
    rw [mul_assoc,bias_mass,sq,← exp_add,← exp_add,Real.one_le_exp_iff]
    linarith only [(h.charges p).1,h.log_lower]
  · intro p
    rw [bias_mass,Real.one_le_exp_iff]
    linarith only [charge_nonneg F p]
  · intro J hJ
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul h.penalty_exp (h.card_le hJ) (Nat.cast_nonneg _) (exp_pos _).le)
      (exp_pos (-40*log L)).le) hnum' (by norm_num) (by positivity)).trans
    have he := h.log_lower
    rw [← exp_log hl,Real.log_exp,← exp_add,← exp_add,← exp_add,Real.exp_le_one_iff]
    linarith only [he]
  · intro J hJ
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hnum (h.card_le hJ) (Nat.cast_nonneg _) hl.le)
      (exp_pos (-2*log L)).le).trans
    rw [← exp_log hl,Real.log_exp,← exp_add,← exp_add,Real.exp_le_one_iff]
    linarith
  · intro J hJ
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (h.card_le hJ) (exp_pos (-10*log L)).le)
      hnum' (by norm_num) (by positivity)).trans
    rw [← exp_log hl,Real.log_exp,← exp_add,← exp_add,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [h.log_lower]
  intro p
  apply (pow_le_pow_left₀ h.penalty h.penalty_exp 4).trans
  rw [← charge_eq F p,← Real.exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith only [(h.charges p).1,h.log_lower]


omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma price_small (h : Scale F L a S r c) :
    lowPrice c (1000*log L) ⌊L^2⌋₊ ≤ exp (-169*log L) := by
  have hl := h.positive
  have h2 : (2:ℝ) ≤ L := by linarith only [h.large]
  unfold lowPrice
  apply (mul_le_mul (Nat.floor_le (sq_nonneg _)) (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ h.penalty h.penalty_exp 4) (by positivity) hl.le)
    (exp_pos _).le) (by positivity) (sq_nonneg L)).trans
  rw [← exp_log hl,Real.log_exp,← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,
    ← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith

omit [∀ p, AddCommGroup (F p)] in
lemma price_big (h : Scale F L a S r c) : grossPrice F c S ≤ exp S := by
  have hl := h.positive
  have h2 : (2:ℝ) ≤ L := by linarith only [h.large]
  have hh : sieveB F ≤ L := by linarith only [h.mass,h.last,h.large]
  have hn : 0 ≤ sieveB F := sum_nonneg fun p _ => (sieve_w_pos F p).le
  unfold grossPrice
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ h.penalty h.penalty_exp 4) (by positivity) hl.le)
    (exp_pos _).le) hh hn (by positivity)).trans
  rw [← exp_log hl,Real.log_exp,← Real.exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith only [h.log_lower,h.small]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma price_absorb (h : Scale F L a S r c) :
    32 * (exp S * exp (-50*S) + 4*exp (-169*log L)) ≤ exp (-2*log L)^3/4/2 := by
  have hsmall : exp S * exp (-50*S) ≤ exp (-169*log L) := by
    rw [← exp_add,exp_le_exp]
    linarith only [h.log_lower,h.small]
  have hle : (1280:ℝ) * exp (-169*log L) ≤ exp (-2*log L)^3 := by
    have hn : (1280:ℝ) ≤ L := by linarith only [h.large]
    apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    rw [← exp_log h.positive,Real.log_exp,← exp_add,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [h.log_lower]
  linarith only [hle,hsmall]

variable [NeZero N]

lemma fees (h : Scale F L a S r c) (hL : L = 3 * log B)
    {q : ∀ p, Grid N →+ F p} (hq : Residues F q B L) :
    Fees F q (priceAt F c) (step N) (exp (-169*log L)) (exp S*((N:ℝ)/B)^2)
      (exp S) (exp (-50*S)) (exp (-2*log L)) := by
  refine ⟨(exp_pos _).le,(exp_pos _).le,by positivity,
    (priceAt_total F c fun p => (h.charges p).2).trans h.price_big,?_,h.price_absorb⟩
  intro x hx
  rcases hq.gap F q (h.box_pos hL) x hx with hm | hm
  · apply ((price_low F q c (fun p => (h.charges p).1) hm).trans h.price_small).trans
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sq_nonneg _))
  apply ((price_high F q c (fun p => (h.charges p).2) x).trans h.price_big).trans
  rw [mul_assoc (exp S)]
  exact le_add_of_nonneg_of_le (exp_pos _).le (le_mul_of_one_le_right (exp_pos _).le hm)

omit [NeZero N] in
lemma variation_budget (h : Scale F L a S r c) (hL : L = 3*log B) :
    786432 * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) * exp (2*a/1000)^2 ≤
      exp (-2*log L)^3 * exp (-(3.6*a + sieveB F)) * B^2 := by
  have h1 : c^2 * (Fintype.card P:ℝ)^2 ≤ exp (6*S) := by
    apply (mul_le_mul (pow_le_pow_left₀ h.penalty h.penalty_exp_cap 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.size 2) (sq_nonneg _) (sq_nonneg _)).trans
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,exp_le_exp]
    norm_num
    linarith
  have h2 : (786432:ℝ) * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) ≤ L^2 * exp S * exp (6*S) := by
    have hx : 1 + c^2 * (Fintype.card P:ℝ)^2 ≤ 2 * exp (6*S) := by
      have he : 1 ≤ exp (6*S) := Real.one_le_exp_iff.mpr (by linarith only [h.cap_nonneg])
      linarith only [h1,he]
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 786432 * exp S)).trans
    rw [← mul_assoc]
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.large 2) (exp_pos S).le
    exact mul_le_mul_of_nonneg_right (by linarith only [hh,(exp_pos S).le]) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans
  have he : exp (2*log B) = (B:ℝ)^2 := by rw [two_mul,exp_add,exp_log (h.box_pos hL),sq]
  rw [← he,← exp_log h.positive,Real.log_exp,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith only [h.log_lower,h.small,h.last,h.mass,h.cut,hL]

lemma cost (h : Scale F L a S r c) (hL : L = 3*log B) :
    32 * (exp S * ((N:ℝ)/B)^2) *
      motionCost P (Fin 6) c (exp (2*a/1000)/N) (exp (2*a/1000)/N) ≤
      exp (-2*log L)^3/4/2 * exp (-(3.6*a+sieveB F)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hb := h.box_pos hL
  have he : 32 * (exp S * ((N:ℝ)/B)^2) *
      motionCost P (Fin 6) c (exp (2*a/1000)/N) (exp (2*a/1000)/N) =
      (786432 * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) * exp (2*a/1000)^2) /
      (8 * B^2) := by
    rw [motionCost,Fintype.card_fin]
    push_cast
    field_simp
    ring
  rw [he,div_le_iff₀ (by positivity)]
  exact (h.variation_budget hL).trans_eq (by ring)

end Scale

end
end NineCM.Fock

end
section

/-! The same family of inverses works for every nonpositive spectral
shift. The unshifted operator is symmetric and bounded below by −r. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
open Real (exp exp_pos exp_add)
variable {P H Γ : Type*} [Fintype H] [DecidableEq H] [AddCommGroup Γ]

variable {F : P → Type*} [Fintype P] [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]


variable {N B : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {L a S r c : ℝ} {T : Cubic81.Small.Symbol (Grid N) H} {Φ : P → Cubic81.Small.Symbol (Grid N) H}

namespace Symbols

open scoped ComplexOrder in
lemma mask_symm (h : Symbols F q a S r c T Φ) (β : Freq N) (p : P) (y : SieveRow F) :
    (masks F q Φ β p y).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (h.mask p _).1).isHermitian

lemma quad (h : Symbols F q a S r c T Φ) (ℓ : ℝ) (β : Freq N)
    (u : SieveRow F → H → ℂ) :
    (rDot u (system F q (mainBlock T r ℓ) c Φ β u)).re =
      ((1-ℓ) * rSq u - r * ∑ y, (star (u y) ⬝ᵥ (T (β+rowShift F q y) *ᵥ u y)).re) +
        c * ∑ p, ∑ y, vecSq (Φ p (β+rowShift F q y) *ᵥ mean F p u y) := by
  rw [system,row_form F _ _ _ (masks_fixed F q h.fixed β) (h.mask_symm β)]
  simp only [prof,masks,main_quad,sum_sub_distrib,← mul_sum,rSq]

lemma admissible (h : Symbols F q a S r c T Φ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    Admissible F q a (mainBlock T r ℓ) c Φ := by
  refine ⟨h.fixed,h.mask,?_⟩
  intro β u hu
  change rSq u / 2 ≤ (rDot u (system F q (mainBlock T r ℓ) c Φ β u)).re
  rw [h.quad]
  apply le_trans (h.lower β u hu)
  exact add_le_add (sub_le_sub (le_mul_of_one_le_left (rSq_nn u)
    (by linarith only [hℓ] : 1 ≤ 1-ℓ)) le_rfl) le_rfl

lemma symmetric (h : Symbols F q a S r c T Φ) (β : Freq N)
    (u v : SieveRow F → H → ℂ) :
    rDot u (system F q (mainBlock T r 0) c Φ β v) =
      rDot (system F q (mainBlock T r 0) c Φ β u) v :=
  row_symmetric F _ _ _ (fun _ => main_symm _ _ _ (h.target _).1)
    (masks_fixed F q h.fixed β) (h.mask_symm β) u v

lemma bounded (h : Symbols F q a S r c T Φ) (s : Scale F L a S r c) (β : Freq N)
    (u : SieveRow F → H → ℂ) :
    -r * rSq u ≤ (rDot u (system F q (mainBlock T r 0) c Φ β u)).re := by
  rw [h.quad]
  have he : (∑ y, (star (u y) ⬝ᵥ (T (β+rowShift F q y) *ᵥ u y)).re) ≤ rSq u :=
    sum_le_sum fun _ _ => (mul_quad_le _ _).trans
      (mul_le_of_le_one_left (vecSq_nn _) (norm_contract (h.target _)))
  apply le_add_of_le_of_nonneg _ (mul_nonneg s.penalty
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => vecSq_nn _))
  have hr := mul_le_mul_of_nonneg_left he (zero_le_one.trans s.gain)
  linarith only [hr,rSq_nn u]

lemma regular (h : Symbols F q a S r c T Φ) (s : Scale F L a S r c) (ℓ : ℝ) :
    Regular (mainBlock T r ℓ) Φ (step N) (exp (2*a/1000)/N) (exp (2*a/1000)/N) := by
  have he : exp (2*a/1000) = exp (a/1000)*exp (a/1000) := by
    rw [← exp_add]; congr 1; ring
  have h2 : 2 ≤ exp (a/1000) := by linarith only [s.base,Real.add_one_le_exp (a/1000)]
  constructor
  · intro β i
    rw [mainBlock,mainBlock,sub_sub_sub_cancel_left,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans s.gain),norm_sub_rev,he,mul_div_assoc]
    exact mul_le_mul s.gain_le (h.target_step _ _) (norm_nonneg _) (exp_pos _).le
  intro p β i
  rw [he,mul_div_assoc]
  exact (block_sq_step (h.mask _ _) (h.mask _ _)).trans
    (mul_le_mul h2 (h.mask_step _ _ _) (norm_nonneg _) (exp_pos _).le)

theorem inverse [∀ p, Nontrivial (F p)] (h : Symbols F q a S r c T Φ)
    (s : Scale F L a S r c) (hL : L = 3 * Real.log B) (hq : Residues F q B L)
    {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    ∃ U, Cert F q (chargeSet F (a+S)) (mainBlock T r ℓ) c Φ (exp (-0.05*a)) U :=
  charged_inverse F q (by linarith only [s.base]) s.cap_le s.cap_nonneg s.mass_le
    (fun p => (s.charges p).2) s.cap_penalty h.dimension s.estimate (h.admissible hℓ)
    (h.regular s ℓ) (s.fees hL hq) h.rare (s.cost hL)

end Symbols

end
end NineCM.Fock

end
