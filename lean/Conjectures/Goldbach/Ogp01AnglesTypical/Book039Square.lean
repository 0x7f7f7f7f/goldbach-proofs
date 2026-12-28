import Conjectures.Goldbach.Ogp01AnglesTypical.Book005AngleLaw
import Conjectures.Goldbach.Ogp01AnglesTypical.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book011Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesTypical.Book019Typical
import Conjectures.Goldbach.Ogp01AnglesTypical.Book036Dual
import Conjectures.Goldbach.Ogp01AnglesTypical.Book037Square
import Conjectures.Goldbach.Ogp01AnglesTypical.Book038Cubic
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Cancel.Rotation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
variable [NeZero b]
open scoped ZMod
lemma hat_rotate (a : (ZMod b)ˣ) (j : ZMod b) :
    (ψ a) * Periodic.hat ψ (a*j) = Periodic.hat ψ j := by
  rw [Periodic.hat,Periodic.hat,← mul_div_assoc,ZMod.dft_apply,ZMod.dft_apply,mul_sum]
  congr 1
  rw [← Equiv.sum_comp a.mulLeft (fun x : ZMod b => stdAddChar (-(x*j)) • ψ x)]
  refine sum_congr rfl fun k _ => ?_
  rw [Units.mulLeft_apply,map_mul,smul_eq_mul,smul_eq_mul,mul_left_comm (ψ a),
    show k*(a*j) = (a:ZMod b)*k*j by ring]
lemma layer_rotate (a : (ZMod b)ˣ) (d r e i l : ℕ) (j : ZMod b) (p neg : Bool) :
    ((ψ^3 : DirichletCharacter ℂ b) a) * layer m₀ ψ d r e i l (a*j) p neg =
      layer m₀ ψ d r e i l j p neg := by
  rw [layer,layer]
  split
  · rw [batch,batch,← hat_rotate (ψ^3) a j];ring
  rw [mul_zero]
lemma holds_rotate (a : (ZMod b)ˣ) (e : ℕ) (j : ZMod b) (neg : Bool) (n : ℕ) :
    holds b e (a*j).val neg n 0 ↔ holds b e j.val neg n 0 := by
  rw [holds,holds,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simp only [zero_sub,neg_eq_zero]
  rw [show (sign neg:ZMod b)*n*e*((a:ZMod b)*j) =
      (a:ZMod b)*((sign neg:ZMod b)*n*e*j) by ring, a.mul_right_eq_zero]
end GLPrime.Eisen.Quartic.Dual
end
end

-- Cancel.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
variable [NeZero b]
lemma diag_rotate (a : (ZMod b)ˣ) (d r e i l : ℕ) (j : ZMod b) (p neg : Bool)
    (M L ω t u Q : ℝ) (z : ℕ × ℕ) :
    (frame m₀ ψ d r e i l (a*j:ZMod b).val p neg M L ω t u).diag Q z =
    (frame m₀ ψ d r e i l j.val p neg M L ω t u).diag Q z := by
  simp only [Frame.diag,Frame.sumV,Frame.cell,Frame.ink,Frame.delta,frame,color]
  by_cases hh : diff neg ((index b d r e i l).l*z.1) ((index b d r e i l).i*z.2) = 0
  · simp only [hh,ite_true,Int.zero_ediv,ink,holds_rotate,Frame.model,Frame.source]
  simp only [hh,ite_false]
lemma rotate_sum {F : ZMod b → ℂ} (hn : ψ^3 ≠ 1)
    (h : ∀ (a : (ZMod b)ˣ) j, (ψ^3 : DirichletCharacter ℂ b) a * F (a*j) = F j) :
    ∑ j, F j = 0 := by
  by_contra hz
  apply hn
  refine MulChar.ext fun a => ?_
  have he := congrArg (fun t : ℂ => (ψ^3 : DirichletCharacter ℂ b) a * t)
    (Equiv.sum_comp a.mulLeft F)
  simp only [mul_sum,Units.mulLeft_apply,h] at he
  rw [MulChar.one_apply a.isUnit]
  apply mul_right_cancel₀ hz
  rw [one_mul,mul_sum]
  exact he.symm
def diagonalRun (d r e : ℕ) (M L ω t u Q : ℝ) :=
  ∑ i ∈ support d r, ∑ l ∈ support d r, ∑ j : ZMod b, ∑ p : Bool, ∑ neg : Bool,
    layer m₀ ψ d r e i l j p neg *
      ∑' z, (frame m₀ ψ d r e i l j.val p neg M L ω t u).diag Q z
lemma diagonalRun_zero (hn : ψ^3 ≠ 1) (d r e : ℕ) (M L ω t u Q : ℝ) :
    diagonalRun m₀ ψ d r e M L ω t u Q = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun l _ => rotate_sum ψ hn ?_
  intro a j
  simp only [mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun neg _ => by
    rw [← mul_assoc,layer_rotate]
    exact congrArg (fun A : ℂ => _ * A) (tsum_congr
      (diag_rotate m₀ ψ a d r e i l j p neg M L ω t u Q))
end GLPrime.Eisen.Quartic.Dual
end
end

-- Cancel.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
variable {m₀ : Datum} {H : ℕ} {B y : ℝ}
theorem Budget.price_mono_sum {ι : Type*} {S : Finset ι} {F : ι → ℂ}
    (h : Budget m₀ b B L M t u ω H) (a b : ℕ) (hc : (S.card:ℝ) ≤ B^a)
    (hd : ∀ i ∈ S, ‖F i/Q‖ ≤ Frame.price B M b (-Frame.saving)) :
    ‖(∑ i ∈ S, F i)/Q‖ ≤ Frame.price B M (a+b) (-Frame.saving) := by
  rw [sum_div]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hd).trans
  rw [sum_const,nsmul_eq_mul]
  have := h.pos
  have := zero_lt_one.trans_le h.length
  apply (mul_le_mul_of_nonneg_right hc (by unfold Frame.price; positivity :
    0 ≤ Frame.price B M b (-Frame.saving))).trans_eq
  rw [Frame.price,Frame.price,pow_add]
  ring
variable [NeZero b]
theorem SizedAt.piece_clean (h : SizedAt m₀ b B L M t u ω H Q x)
    (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) (he : e ∈ Icc 1 H)
    (hi : i ∈ support d r) (hl : l ∈ support d r) (j : ZMod b) (p neg : Bool) :
    ‖layer m₀ ψ d r e i l j p neg *
        (frame m₀ ψ d r e i l j.val p neg M L ω t u).value Q / Q -
      layer m₀ ψ d r e i l j p neg *
        (∑' z, (frame m₀ ψ d r e i l j.val p neg M L ω t u).diag Q z) / Q‖ ≤
      Frame.price B M 92 (-Frame.saving) := by
  rw [mul_div_assoc,mul_div_assoc,← mul_sub,norm_mul]
  rw [← sub_div,Frame.value_eq,add_sub_cancel_left]
  have hf := h.frame_bound ψ hd hr he hi hl j.val p neg
  have hh := (hf.off_total h.prices).trans (hf.price_mono (by decide : 60 ≤ 62) le_rfl)
  have := h.pos
  apply (mul_le_mul (h.layer_bound ψ hd hr hi hl e j p neg) hh (norm_nonneg _) (by positivity)).trans_eq
  rw [Frame.price,Frame.price]
  change B^30 * (B^62 * M^(-Frame.saving)) = _
  ring
theorem SizedAt.run_clean (h : SizedAt m₀ b B L M t u ω H Q x)
    (hn : ψ^3 ≠ 1)
    (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) (he : e ∈ Icc 1 H) :
    ‖run m₀ ψ d r e M L ω t u Q / Q‖ ≤
      Frame.price B M 99 (-Frame.saving) := by
  have hc : ((univ : Finset Bool).card:ℝ) ≤ B^1 := by simpa using h.large
  have hj : ((univ : Finset (ZMod b)).card:ℝ) ≤ B^1 := by simpa [ZMod.card] using h.base
  have hi := h.count hd hr
  rw [← sub_zero (run m₀ ψ d r e M L ω t u Q / Q),
    ← zero_div (Q:ℂ),← diagonalRun_zero m₀ ψ hn d r e M L ω t u Q]
  unfold run diagonalRun
  apply h.price_sum 2 97 hi
  intro i hi'
  apply h.price_sum 2 95 hi
  intro l hl
  apply h.price_sum 1 94 hj
  intro j _
  apply h.price_sum 1 93 hc
  intro p _
  apply h.price_sum 1 92 hc
  exact fun neg _ => h.piece_clean ψ hd hr he hi' hl j p neg
theorem SizedAt.single_clean (h : SizedAt m₀ b B L M t u ω H Q x)
    (hn : ψ^3 ≠ 1) :
    ‖Select.surface m₀ ψ ⌊L*Q⌋₊ H (weightAt Q ω) x t u / Q‖ ≤
    Frame.price B M 102 (-Frame.saving) := by
  have hc : ((Icc 1 H).card:ℝ) ≤ B^1 := by simpa [Nat.card_Icc] using h.level_le
  rw [link m₀ ψ (zero_le_one.trans h.width) (zero_lt_one.trans_le h.q) h.scale,total]
  apply h.price_mono_sum 1 101 hc
  intro d hd
  apply h.price_mono_sum 1 100 hc
  intro r hr
  apply h.price_mono_sum 1 99 hc
  exact fun _ he => h.run_clean ψ hn hd hr he
end GLPrime.Eisen.Quartic.Dual
end
end

-- Cancel.Mean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
omit [NeZero b] in
lemma from_diff {x y : ℂ} {A B : ℝ} (h₁ : ‖x-y‖ ≤ A) (h₂ : ‖y‖ ≤ B) :
    ‖x‖ ≤ A+B := by
  simpa using (norm_add_le (x-y) y).trans (add_le_add h₁ h₂)
theorem Zone.clean_retained (h : Zone Y L Q x) (hn : ψ^3 ≠ 1) (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (t u v : ℝ) :
    ‖single ψ m₀ (gate L) L (t-π*v) (u+π*v) (2*π*v) Q (x-1) / Q‖ ≤
      C^102 * load t u v^102 / L := by
  apply ((h.sized hc hb t u v).single_clean ψ hn).trans
  rw [Dual.Frame.price,bound,mul_pow,mul_pow,mul_assoc _ ((L^192)^102)]
  exact (mul_le_mul_of_nonneg_left h.decay (by
    have := hc.pos; have := load_pos t u v; positivity)).trans_eq (by ring)
theorem Zone.clean_raw_compare (h : Zone Y L Q x) (hi : Select.Suitable m₀ b) (hn : ψ^3 ≠ 1)
    (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (hd : 0 ≤ D) (hD : Trim.Clipping m₀ η D) (t u v : ℝ) :
    ‖initial ψ m₀ L Q (x-1) (t-π*v) (u+π*v) (2*π*v)/Q‖ ≤
      (4*(D*b) + C^102)*load t u v^102/L := by
  have h₁ := h.clipped ψ hi hd hD t u v
  have h₂ := h.clean_retained ψ hn hc hb t u v
  apply (from_diff h₁ h₂).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ h.L_pos.le
  have := load_pos t u v
  nlinarith [show 0 ≤ D*b*load t u v^102 by positivity]
theorem Zone.clean_head_compare (h : Zone Y L Q x) (hi : Select.Suitable m₀ b) (hn : ψ^3 ≠ 1)
    (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (hd : 0 ≤ D) (hD : Trim.Clipping m₀ η D) (t u v : ℝ) :
    ‖head m₀ ψ L Q x t u v/Q‖ ≤
      money C (D*b) * bandwidth t u^102 / L * expense 102 v := by
  have ht : ‖transfer 1 t u v‖ ≤ 2*Outer.cost * tail v * Real.exp 1 := by
    rw [transfer_norm,one_pow]
    exact mul_le_mul_of_nonneg_right
      ((strip_bound (by norm_num) le_rfl).spec_bound v) (Real.exp_pos _).le
  rw [head,mul_div_assoc,norm_mul]
  have hp := cost_pos
  have ht' := tail_nn v
  apply (mul_le_mul ht (h.clean_raw_compare ψ hi hn hc hb hd hD t u v) (norm_nonneg _) (by positivity)).trans_eq
  rw [money,load,expense,mul_pow]
  ring
omit [NeZero b] in
theorem clean_head_price (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ψ^3 ≠ 1 → ∀ ⦃Y L Q x : ℝ⦄, Zone Y L Q x → ∀ t u : ℝ,
      ‖headSum m₀ ψ L Q x t u/Q‖ ≤
        A * b^102 * bandwidth t u^102 / L := by
  obtain ⟨C,hc⟩ := rates_exist m₀
  obtain ⟨D,hd,hD⟩ := Trim.clipping m₀ η_pos (by norm_num [η])
  have hτ := tariff_nn 102
  have h₀ := cost_pos
  have h₁ := hc.pos
  refine ⟨money C D * tariff 102,by unfold money; positivity,?_⟩
  intro b _ ψ hi hn Y L Q x h t u
  have hb := NeZero.pos b
  have hb' : 2*(b:ℝ) ≤ C*b :=
    mul_le_mul_of_nonneg_right (by linarith [hc.constant]) (Nat.cast_nonneg _)
  rw [← head_integral m₀ ψ h.Q_pos,← integral_div]
  have hΛ := bandwidth_pos t u
  have hl := h.L_pos
  have hm : money (C*b) (D*b) ≤ money C D * b^102 := by
    rw [money,money,mul_assoc _ (4*D+C^102),add_mul,mul_pow,mul_assoc (4:ℝ)]
    have hb1 : (b:ℝ) ≤ (b:ℝ)^102 := le_self_pow₀ (by exact_mod_cast hb) (by decide)
    gcongr
  apply (integral_bound (h.clean_head_compare ψ hi hn (hc.mul hb) hb' hd.le hD t u)).trans
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) hl.le) hτ).trans_eq (by ring)
omit [NeZero b] in
theorem clean_aggregate_price (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ψ^3 ≠ 1 → ∀ ⦃Y L Q x : ℝ⦄, Zone Y L Q x → ∀ t u : ℝ,
      ‖full ψ m₀ Q x t u‖ ≤
        A * b^102 * bandwidth t u^102 / L := by
  obtain ⟨A,hA,ha⟩ := clean_head_price m₀
  obtain ⟨D,hD,hd⟩ := Trim.clipping m₀ η_pos (by norm_num [η])
  let G := 2^24 * farCost D * tariff 9
  have hG : 0 ≤ G := by
    have := cost_pos
    have := tariff_nn 9
    unfold G farCost
    positivity
  refine ⟨G+A,by positivity,?_⟩
  intro b _ ψ hi hn Y L Q x h t u
  have hL := h.L_pos
  have hΛ := band_one t u
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hv : G * b * bandwidth t u^9 / L ≤ G * b^102 * bandwidth t u^102 / L := by
    have := bandwidth_pos t u
    gcongr
    · exact le_self_pow₀ hb (by decide)
    · norm_num
  have h₁ := (h.rest_price ψ hi hD hd t u).trans hv
  have h₂ := ha ψ hi hn h t u
  apply (from_diff h₁ h₂).trans_eq
  ring
omit [NeZero b] in
theorem clean_square_compare (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ψ^3 ≠ 1 → ∀ ⦃Y L Q x : ℝ⦄, Zone Y L Q x → ∀ t u : ℝ,
      ‖mean ψ m₀ x t u‖ ≤
        A * b^105 * bandwidth t u^102 / Real.sqrt L := by
  obtain ⟨A,hA,ha⟩ := first_price m₀
  obtain ⟨B,hB,hb⟩ := clean_aggregate_price m₀
  have hw := area_pos
  refine ⟨(A+B)/area,by positivity,?_⟩
  intro b _ ψ hi hn Y L Q x h t u
  have hl := h.L_pos
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hΛ := band_one t u
  have hΛ' := bandwidth_pos t u
  have h₂ : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_iff]
    exact ⟨hl.le,le_self_pow₀ h.l (by decide)⟩
  have hv : A * b^5 * bandwidth t u^3 / Real.sqrt L ≤
      A * b^102 * bandwidth t u^102 / Real.sqrt L := by gcongr <;> norm_num
  have h₁ := (ha ψ h t u).trans hv
  rw [norm_sub_rev] at h₁
  have h₄ := (hb ψ hi hn h t u).trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) h₂)
  have he : ‖(density b:ℂ)*mean ψ m₀ x t u‖ ≤
      (A+B)*b^102*bandwidth t u^102 / Real.sqrt L := by
    apply (from_diff h₁ h₄).trans_eq
    ring
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos density_pos] at he
  apply le_of_mul_le_mul_left _ hw
  apply (mul_le_mul_of_nonneg_right (density_large (b:=b)) (norm_nonneg _)).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he (show 0 ≤ (b:ℝ)^3 by positivity)).trans_eq
    (by field_simp)
omit [NeZero b] in
theorem clean_nearby (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ψ^3 ≠ 1 → ∀ x : ℝ, start ≤ x → ∀ t u : ℝ,
      ‖mean ψ m₀ x t u‖ ≤ A * b^105 * bandwidth t u^102 * Real.exp (-rate*x) := by
  obtain ⟨A,ha,hA⟩ := clean_square_compare m₀
  refine ⟨A,ha,?_⟩
  intro b _ ψ hi hn x hx t u
  let r := x / (2-6*η)
  have hp : 0 < 2-6*η := by norm_num [η]
  have he : (2-6*η)*r = x := mul_div_cancel₀ x hp.ne'
  have hr : 0 < r := div_pos (start_pos.trans_le hx) hp
  have h₂ : x ≤ 2*r := by linarith [mul_pos η_pos hr]
  have hs : 1 ≤ r*η := by
    have h₁ := (div_le_iff₀ η_pos).mp hx
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ η_pos.le]
  have hz : x+1 ≤ (2-3*η)*r := by linarith only [he,hs]
  have hu := zone_exp hs he.le ((le_add_of_nonneg_right zero_le_one).trans hz)
  apply (hA ψ hi hn hu t u).trans
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    div_eq_mul_inv,← Real.exp_neg]
  have := bandwidth_pos t u
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,rate]
  linarith only [mul_le_mul_of_nonneg_right h₂ η_pos.le]
end GLPrime.Eisen.Quartic.Outer
end
end

-- Cancel.Cubic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Square
theorem no_residue (m₀ : Datum) {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b)
    (hb : Select.Suitable m₀ b) (hn : ψ^3 ≠ 1) :
    Square.regular m₀ ψ 1 = 0 := by
  obtain ⟨A,hA,ha⟩ := clean_nearby m₀
  have hh : mainTerm m₀ ψ 0 = 0 :=
    main_unique m₀ ψ 0 (C := A*b^105*bandwidth 0 0^102) (by
      intro x hx
      simpa only [sub_zero] using ha ψ hb hn x hx 0 0)
  rw [Square.regular,ite_eq_left (by norm_num : (1:ℂ).re < 5/2),
    continuation,lifted,hh]
  simp
theorem cubic (m₀ : Datum) {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b)
    (hb : Select.Suitable m₀ b) (h : Square.regular m₀ ψ 1 ≠ 0) :
    ψ^3 = 1 := by
  by_contra hn
  exact h (no_residue m₀ ψ hb hn)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Axis.Stable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
def Peak (a : ℕ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
    F s = (s-1)*LSeries a s
def Stable (a : ℕ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
    F s = Complex.exp (LSeries a s)
lemma Peak.erase (h : Peak a) (ha : Euler a A) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
      F s = (s-1)*Complex.exp (LSeries (selected a) s) := by
  obtain ⟨F,hf,hn,he⟩ := h
  have hu : InStrip (1/4) 1 := by norm_num [InStrip]
  have hg := (ha.remove (d:=1/4) le_rfl (q:=1) 1 hu).1
  refine ⟨_,hf.mul hg,mul_ne_zero hn (Complex.exp_ne_zero _),fun s hs => ?_⟩
  rw [Pi.mul_apply,he s hs,ha.expansion hs,Function.comp_apply,Pi.neg_apply,mul_assoc,
    ← Complex.exp_add]
  congr 2
  abel
lemma stable_ratio (h : Peak a) (h' : Peak g) (ha : Euler a A) (hg : Euler g B) :
    Stable (selected a - selected g) := by
  obtain ⟨F,hf,hn,he⟩ := h.erase ha
  obtain ⟨G,hG,hN,hE⟩ := h'.erase hg
  refine ⟨_,hf.div hG hN,div_ne_zero hn hN,fun s hs => ?_⟩
  have hh : s-1 ≠ 0 := factor_ne true hs
  rw [Pi.div_apply,he s hs,hE s hs,mul_div_mul_left _ _ hh,
    LSeries_sub (bounded_sum ha.bounded hs) (bounded_sum hg.bounded hs),Complex.exp_sub]
lemma Stable.change {S : Finset ℕ} (h : Stable a) (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ n, ‖a n‖ ≤ A) (hg : ∀ n, ‖g n‖ ≤ B)
    (he : ∀ n ∉ S, a n = g n) : Stable g := by
  obtain ⟨F,hf,hn,he'⟩ := h
  have hh : AnalyticAt ℂ (Complex.exp ∘ diff S a g) 1 := (diff_analytic hp a g _).cexp
  refine ⟨_,hf.mul hh,mul_ne_zero hn (Complex.exp_ne_zero _),fun s hs => ?_⟩
  rw [Pi.mul_apply,he' _ hs,Function.comp_apply,change_eq hs hp ha hg he,← Complex.exp_add, add_sub_cancel]
lemma ordinary_peak [NeZero q] : Peak (Square.plain (1 : DirichletCharacter ℂ q)) := by
  let ψ := (1 : DirichletCharacter ℂ q)
  refine ⟨regularizedL ψ,analytic_regularizedL ψ 1 trivial,
    nonzero ψ (by norm_num),fun s hs => ?_⟩
  simpa [factor,ψ] using Square.plain_eq ψ hs
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP Square
open GLPrime.Line.Satake (P sym)
variable (m₀ : Datum)
lemma second_peak {a : ℕ → ℂ} {c : ℂ} (ha : Euler a A) (h : Saving a c d B)
    (hc : c ≠ 0) : Peak a := by
  refine ⟨value a c true,h.value_analytic (by rw [Complex.one_re];linarith [h.1]),
    by simpa [value,factor] using hc,fun s hs => ?_⟩
  exact value_eq h (by simp) hs (ha.converges s hs)
lemma stable_second : Stable (values m₀ (1 : DirichletCharacter ℂ 1) 2) := by
  let ψ := (1 : DirichletCharacter ℂ 1)
  obtain ⟨P,hP,hN,hF,ht⟩ := Series.depleted m₀.form
  let _ : NeZero P := ⟨hP.ne'⟩
  let _ : NeZero (P*1) := ⟨by simp [hP.ne']⟩
  have g := DM.Exclude.form (q:=P) m₀.form
  obtain ⟨d,B,hd,hd',hB,he⟩ := second_saving g (DM.Exclude.noncm hP m₀.nonCM)
  have hu := ht.second_euler g ψ
  have hy := second_peak hu (he 1 one_pos ψ) (by
    simp [constant,ψ,(DM.mass_pos g).ne'])
  have hn : inflated P ψ = 1 := (DirichletCharacter.changeLevel_eq_one_iff _).mpr rfl
  have hz : Peak (base P ψ) := by
    change Peak (plain (inflated P ψ))
    rw [hn]
    exact ordinary_peak
  have hb := base_euler hF ψ
  exact (stable_ratio hy hz hu hb).change (S := (P*1).primeFactors)
    (fun _ hn => (Nat.mem_primeFactors.mp hn).1) (A:=5) (fun n => by
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans ((add_le_add (hu.bounded n) (hb.bounded n)).trans
        (by norm_num))) (values_bound m₀ ψ 2) (same_two hN hP one_pos ψ)
lemma stable_packet : Stable (packet4 m₀ (1 : DirichletCharacter ℂ 1)) := by
  let ψ := (1 : DirichletCharacter ℂ 1)
  obtain ⟨r₀,hr,hl,h⟩ := large_modulus m₀
  let _ : NeZero (r₀*1) := ⟨by simp [hr.ne']⟩
  let θ := inflated r₀ ψ
  obtain ⟨hi,hp⟩ := h 1
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  obtain ⟨hf,he⟩ := hc θ hi
  have ht : θ = 1 := (DirichletCharacter.changeLevel_eq_one_iff _).mpr rfl
  have hv : InStrip Square.width 1 := by
    simp only [InStrip,Complex.one_re]
    constructor <;> linarith [Square.width_pos]
  have hy : Peak (coeffs m₀ θ) :=
    ⟨regular m₀ θ,(hf 1 hv).1,by rw [ht];exact Rise.principal_nonzero _ hi,he⟩
  have hz : Peak (plain θ) := by rw [ht];exact ordinary_peak
  have hu := square_euler m₀ hp θ
  have hb := plain_euler hp θ
  exact (stable_ratio hy hz hu hb).change (S := (r₀*1).primeFactors)
    (fun _ hn => (Nat.mem_primeFactors.mp hn).1) (A:=17) (fun n => by
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans ((add_le_add (hu.bounded n) (hb.bounded n)).trans
        (by norm_num))) (packet_bound m₀ ψ) (match_packet m₀ ψ hr hl one_pos)
end GLPrime.Eisen.Quartic.Axis
end
end

end Ogp01AnglesTypicalProof
