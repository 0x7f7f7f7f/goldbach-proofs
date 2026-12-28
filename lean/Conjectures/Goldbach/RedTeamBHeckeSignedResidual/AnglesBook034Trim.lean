import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook033Rise
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book034Trim, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Trim.Repeated
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
lemma mass_total (hd : SingleMean m₀ δ D) (hD : 0 < D) (hδ : 0 < δ)
    (hV : 1 ≤ V) (t : ℝ) :
    ∑ w ∈ Icc 1 V, ∑ q ∈ w.divisors, mass m₀ δ t q ≤
      4 * D * height t^3 * (V:ℝ)^exponent δ := by
  have ht := height_pos t
  have hh (M : ℕ) (hM : 1 ≤ M) :
      ∑ q ∈ Icc 1 M, mass m₀ δ t q ≤ D*height t^3*(M:ℝ)^growthRate δ*M := by
    have hu := hd M hM (-t)
    rw [Hybrid.tickets,Finset.sum_sigma,show height (-t) = height t by simp [height] ] at hu
    refine hu.trans_eq ?_
    rw [show exponent δ = growthRate δ+1 by unfold exponent growthRate;ring,
      Real.rpow_add (by exact_mod_cast hM : (0:ℝ) < M),Real.rpow_one]
    ring
  rw [grid V (fun q _ => mass m₀ δ t q)]
  refine le_trans (b:=(V:ℝ) * ∑ q ∈ Icc 1 V, mass m₀ δ t q / q) ?_ ?_
  · rw [Finset.mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hq' : 0 < q := (mem_Icc.mp hq).1
    have he : (↑(V/q:ℕ):ℝ) ≤ (V:ℝ)/q := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self V q
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_right he (mass_nn m₀ δ t q)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (weighted_sum (mass_nn m₀ δ t)
    (by unfold growthRate;linarith) (by positivity) hh V) (Nat.cast_nonneg V)).trans_eq ?_
  rw [show exponent δ = growthRate δ+1 by unfold exponent growthRate;ring,
    Real.rpow_add (by exact_mod_cast hV : (0:ℝ) < V),Real.rpow_one]
  ring
lemma level_total (hp : Price K δ P) (hC : 0 < C) (hc : ToneBound m₀ δ C)
    (hd : SingleMean m₀ δ D) (hD : 0 < D) (hδ : 0 < δ)
    (hd' : 0 < d) (hr : 0 < r) (he : (d:ℝ)*r ≤ K) (hl : 0 < e)
    (hV : 1 ≤ V) (hv : (V:ℝ)*e ≤ K) (hx : 0 ≤ x) (t : ℝ) :
    ∑ w ∈ Icc 1 V, level m₀ e w d r x t ≤
      4*C*D*P^48/d * height t^9 * (V:ℝ)^2 := by
  have hP := zero_lt_one.trans_le hp.one
  have ht := height_pos t
  have hu : (V:ℝ) ≤ K :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hl : (1:ℝ) ≤ e)).trans hv
  have h₁ (w : ℕ) (hw : w ∈ Icc 1 V) :=
    level_price m₀ hp hC hc hd' hr he (mem_Icc.mp hw).1 hl
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hw).2) (by positivity)).trans hv)
      hx t
  refine (sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mass_total m₀ hd hD hδ hV t) (by positivity)).trans ?_
  have he' := hp.power V (by positivity) (hu.trans (le_self_pow₀ hp.large (by decide)))
  have hh : (V:ℝ)^exponent δ ≤ (V:ℝ)^2*P^10 := by
    rw [exponent,Real.rpow_add (by exact_mod_cast hV : (0:ℝ) < V),mul_comm 10 δ,
      Real.rpow_mul (by positivity)]
    norm_num
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity)).trans_eq ?_
  ring
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Joint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open Select (raised joint slot turn multiplierG tag lift)
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
lemma multiplierG_le (χ : DirichletCharacter ℂ q) :
    ‖multiplierG ψ χ‖ ≤ (b:ℝ) := by
  have hh (j : ZMod b) : ‖Periodic.hat ψ j * χ⁻¹ (Select.shift b q j.val)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Periodic.hat_le ψ ψ.norm_le_one _)).trans
      ((χ⁻¹).norm_le_one _)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hh j)).trans_eq ?_)
  simp [ZMod.card]
lemma joint_le [NeZero q] (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q)
    (d r : ℕ) (x t u : ℝ) :
    ‖joint m₀ ψ χ d r x t u‖ ≤ b *
      (spent m₀ χ d r x t + spent m₀ (χ * Select.raised ψ q) d r x u) := by
  have hc : χ * Select.raised ψ q = Select.twist h ψ χ := by
    rw [Select.raised_eq ψ (Select.extendBase h)];rfl
  rw [joint,norm_mul,norm_mul,Select.turn_norm,one_mul,norm_mul,RCLike.norm_conj,
    spent,spent,hc,Select.parity_twist]
  refine mul_le_mul (multiplierG_le (ψ^3) χ) ?_ (by positivity) (by positivity)
  generalize ‖Select.packet m₀ χ _ d r x t‖ = A
  generalize ‖Select.packet m₀ (Select.twist h ψ χ) _ d r x u‖ = B
  nlinarith [sq_nonneg (A-B)]
omit [NeZero b] in
lemma translate (hb : b ∣ w) (e : ℕ) (χ : DirichletCharacter ℂ w) :
    Select.lift e χ * Select.raised ψ (w*e) = Select.lift e (χ * Select.raised ψ w) := by
  rw [Select.raised_eq ψ hb,Select.raised_eq ψ (hb.trans (dvd_mul_right _ e)),
    Select.lift,Select.lift,map_mul,← DirichletCharacter.changeLevel_trans]
lemma joint_total (hw : 0 < w) (he : 0 < e) (h : b^2 ∣ w*e) (hb : b ∣ w)
    (d r : ℕ) (x t u : ℝ) :
    ‖∑ χ : DirichletCharacter ℂ w, joint m₀ ψ (Select.lift e χ) d r x t u‖ ≤ (b:ℝ) *
      (level m₀ e w d r x t + level m₀ e w d r x u) := by
  let _ : NeZero (w*e) := ⟨(Nat.mul_pos hw he).ne'⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun χ _ =>
    joint_le m₀ ψ h (Select.lift e χ) d r x t u)).trans_eq ?_)
  simp_rw [translate ψ hb]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,level,level]
  have hu := Equiv.sum_comp (Equiv.mulRight (Select.raised ψ w))
    (fun χ => spent m₀ (Select.lift e χ) d r x u)
  rw [show (∑ χ, spent m₀ (Select.lift e (χ * Select.raised ψ w)) d r x u) = _ from hu]
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Slot
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open Select (raised joint slot turn multiplierG tag lift)
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
open Select (column surface average)
variable {A : ℝ} {W : ℕ → ℂ}
def Linear (N : ℕ) (A : ℝ) (W : ℕ → ℂ) : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ N → ‖W c‖ ≤ A*c
lemma level_nn (e w d r : ℕ) (x t : ℝ) : 0 ≤ level m₀ e w d r x t :=
  sum_nonneg (fun _ _ => sq_nonneg _)
lemma fee_bound (hp : Price N δ P) (hd : 0 < d) (hr : 0 < r)
    (he : 0 < e) (hw : 0 < w) (hN : d*r*e*w ≤ N) :
    (d*r*e*w:ℝ) / (↑(w*e*r:ℕ).totient:ℝ) ≤ d*P := by
  have hq : 0 < w*e*r := by positivity
  have ht := Nat.totient_pos.mpr hq
  have hl : (↑(w*e*r:ℕ):ℝ) ≤ (N:ℝ)^5 := by
    refine le_trans ?_ (le_self_pow₀ hp.large (by decide))
    rw [Nat.cast_le]
    exact (Nat.le_mul_of_pos_left _ hd).trans ((le_of_eq (by ring)).trans hN)
  have hh := (totient_weight _ hq).trans
    (mul_le_mul_of_nonneg_right (hp.weight _ hl) (by positivity))
  rw [div_le_iff₀ (by positivity),mul_assoc (d:ℝ) P]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d))
  push_cast
  ring
lemma weighted_slot (hp : Price N δ P) (hd : 0 < d) (hr : 0 < r)
    (he : 0 < e) (hw : 0 < w) (hN : d*r*e*w ≤ N)
    (ha : Linear N A W) (hA : 0 ≤ A) (x t u : ℝ) :
    ‖W (d*r*e*w) * slot m₀ ψ d r e w x t u‖ ≤
      A * (d:ℝ) * P * b * (level m₀ e w d r x t + level m₀ e w d r x u) := by
  have hP := zero_le_one.trans hp.one
  have h₁ := level_nn m₀ e w d r x t
  have h₂ := level_nn m₀ e w d r x u
  rw [slot]
  split
  next h =>
    have h₀ := joint_total m₀ ψ hw he h.2.2.1 h.2.2.2 d r x t u
    have hb : ‖ψ (d:ZMod b)*Select.mu e‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (Select.mu_small e)
    rw [norm_mul,norm_div,norm_mul,norm_natCast,← mul_div_assoc,mul_comm ‖_‖,
      mul_div_assoc,mul_comm]
    have hf : ‖W (d*r*e*w)‖ / ((w*e*r).totient:ℝ) ≤ A * d * P := by
      refine (div_le_div_of_nonneg_right (ha _ (by positivity) hN) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_div_assoc,mul_assoc A (d:ℝ)]
      exact mul_le_mul_of_nonneg_left (fee_bound hp hd hr he hw hN) hA
    rw [mul_assoc (A * d * P)]
    exact mul_le_mul hf ((mul_le_of_le_one_left (norm_nonneg _) hb).trans h₀)
      (by positivity) (by positivity)
  rw [mul_zero,norm_zero]
  positivity
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Column
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open Select (raised joint slot turn multiplierG tag lift)
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
open Select (column surface average)
variable {A : ℝ} {W : ℕ → ℂ}
def size (t u : ℝ) := height t^9+height u^9
lemma size_pos (t u : ℝ) : 0 < size t u := add_pos (pow_pos (height_pos t) _) (pow_pos (height_pos u) _)
def price (C D P A : ℝ) (b N : ℕ) (t u : ℝ) :=
  4*C*D*P^49*A*b*size t u*N^2
lemma price_nn (hC : 0 < C) (hD : 0 < D) (hP : 1 ≤ P) (hA : 0 ≤ A)
    (b N : ℕ) (t u : ℝ) : 0 ≤ price C D P A b N t u := by
  have := size_pos t u
  unfold price;positivity
lemma column_bound (hp : Price N δ P) (hC : 0 < C) (hc : ToneBound m₀ δ C)
    (hD : 0 < D) (hm : SingleMean m₀ δ D) (hδ : 0 < δ)
    (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (ha : Linear N A W) (hA : 0 ≤ A) (hx : 0 ≤ x) (t u : ℝ) :
    ‖column m₀ ψ N W d r e x t u‖ ≤ price C D P A b N t u / (d*r*e:ℝ)^2 := by
  have hP := zero_lt_one.trans_le hp.one
  rw [Select.column_eq m₀ ψ N W hd hr he]
  let V := N/(d*r*e)
  have hj : 0 < d*r*e := by positivity
  by_cases hV : 1 ≤ V
  · have hk : d*r*e * V ≤ N := Nat.mul_div_le _ _
    have hf : (d:ℝ)*r ≤ N := by
      exact_mod_cast (Nat.le_mul_of_pos_right _ he).trans
        ((Nat.le_mul_of_pos_right _ hV).trans hk)
    have hg : (V:ℝ)*e ≤ N := by
      have hg : V*e ≤ N := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hr))).trans hk
      exact_mod_cast hg
    have hh (w) (hw : w ∈ Icc 1 V) := weighted_slot m₀ ψ hp hd hr he (mem_Icc.mp hw).1
      ((Nat.mul_le_mul_left _ (mem_Icc.mp hw).2).trans hk) ha hA x t u
    refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    have hu (z : ℝ) := level_total m₀ hp hC hc hm hD hδ hd hr hf he hV hg hx z
    refine (mul_le_mul_of_nonneg_left (add_le_add (hu t) (hu u)) (by positivity)).trans ?_
    have h₀ : (V:ℝ)^2 ≤ (N:ℝ)^2 / (d*r*e:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity),← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [mul_comm]; exact_mod_cast hk) 2
    have hs := size_pos t u
    refine le_trans (b:=4*C*D*P^49*A*b*size t u*(V:ℝ)^2) ?_ ?_
    · unfold size
      apply le_of_eq
      field_simp
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_
    unfold price
    ring
  have hv : Icc 1 V = ∅ := Icc_eq_empty_of_lt (not_le.mp hV)
  rw [hv,sum_empty,norm_zero]
  exact div_nonneg (price_nn hC hD hp.one hA _ _ _ _) (sq_nonneg _)
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Cube
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open Select (raised joint slot turn multiplierG tag lift)
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
open Select (column surface average)
variable {A : ℝ} {W : ℕ → ℂ}
def box (N : ℕ) := (Icc 1 N) ×ˢ (Icc 1 N) ×ˢ (Icc 1 N)
def amount (p : ℕ × ℕ × ℕ) := p.1 * p.2.1 * p.2.2
def fee (p : ℕ × ℕ × ℕ) :=
  Band.decay (1/2) p.1 * (Band.decay (1/2) p.2.1 * Band.decay (1/2) p.2.2)
def cap := Band.decayCost (1/2)^3
lemma cap_nn : 0 ≤ cap := pow_nonneg (Band.decayCost_nn _) _
lemma fee_nn (p : ℕ × ℕ × ℕ) : 0 ≤ fee p :=
  mul_nonneg (Band.decay_nn _ _) (mul_nonneg (Band.decay_nn _ _) (Band.decay_nn _ _))
lemma fee_sum (N : ℕ) : ∑ p ∈ box N, fee p ≤ cap := by
  have he := (Band.decay_sum (by norm_num : 0 < (1:ℝ)/2)).sum_le_tsum (Icc 1 N)
    (fun _ _ => Band.decay_nn _ _)
  simp only [box,Finset.sum_product,fee,← Finset.mul_sum,← Finset.sum_mul]
  rw [cap,← sq,show ∀ x:ℝ, x*x^2 = x^3 by intro x;ring]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Band.decay_nn _ _) he _
lemma fee_eq (p : ℕ × ℕ × ℕ) :
    fee p = Real.sqrt (amount p) / (amount p:ℝ)^2 := by
  have he : fee p = (amount p:ℝ)^(-1-1/2:ℝ) := by
    simp only [fee,Band.decay,amount,Nat.cast_mul,
      Real.mul_rpow (by positivity : 0 ≤ (p.1:ℝ)*(p.2.1:ℝ)) (Nat.cast_nonneg p.2.2),
      Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2.1)]
    ring
  rw [he,Real.sqrt_eq_rpow,← Real.rpow_natCast]
  by_cases h : amount p = 0
  · norm_num [h,Real.zero_rpow]
  rw [← Real.rpow_sub (by positivity : 0 < (amount p:ℝ))]
  norm_num
lemma box_sub (h : H ≤ N) : box H ⊆ box N := by
  have ht : Icc 1 H ⊆ Icc 1 N := Icc_subset_Icc le_rfl h
  exact product_subset_product ht (product_subset_product ht ht)
lemma outer (p : ℕ × ℕ × ℕ) (hp : p ∈ box N) (hn : p ∉ box H) :
    max 1 H ≤ amount p := by
  obtain ⟨a,b,c⟩ := p
  simp only [box,mem_product,mem_Icc] at hp hn
  have ha := hp.1.1
  have hb := hp.2.1.1
  have hc := hp.2.2.1
  have h₁ := Nat.le_mul_of_pos_right (a*b) hc
  have h₂ := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
  have h₃ := (Nat.le_mul_of_pos_left b ha).trans h₁
  have h₄ := (Nat.le_mul_of_pos_right a hb).trans h₁
  change max 1 H ≤ a*b*c
  omega
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Clip
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open Select (raised joint slot turn multiplierG tag lift)
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
open Select (column surface average)
variable {A : ℝ} {W : ℕ → ℂ}
def block (N : ℕ) (W : ℕ → ℂ) (x t u : ℝ) (p : ℕ × ℕ × ℕ) :=
  column m₀ ψ N W p.1 p.2.1 p.2.2 x t u
lemma surface_eq (N H : ℕ) (W : ℕ → ℂ) (x t u : ℝ) :
    surface m₀ ψ N H W x t u = ∑ p ∈ box H, block m₀ ψ N W x t u p := by
  simp only [surface,box,Finset.sum_product,block]
lemma cube_error {F : ℕ × ℕ × ℕ → ℂ} (h : H ≤ N) (hB : 0 ≤ B)
    (hf : ∀ p ∈ box N, ‖F p‖ ≤ B / (amount p:ℝ)^2) :
    ‖(∑ p ∈ box N, F p) - ∑ p ∈ box H, F p‖ ≤
      B * cap / Real.sqrt (max 1 H:ℕ) := by
  have hm : 0 < max 1 H := by omega
  rw [le_div_iff₀ (by positivity),← sum_sdiff_eq_sub (box_sub h)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  have hl : ∑ p ∈ box N \ box H, fee p ≤ cap :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => fee_nn p)).trans (fee_sum N)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hB)
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hn,hh⟩ := mem_sdiff.mp hp
  refine (mul_le_mul (hf p hn) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (outer p hn hh)))
    (by positivity) (by positivity)).trans_eq ?_
  rw [fee_eq];ring
theorem clip (hi : Select.Suitable m₀ b) (hp : Price N δ P) (hC : 0 < C) (hc : ToneBound m₀ δ C)
    (hD : 0 < D) (hm : SingleMean m₀ δ D) (hδ : 0 < δ) (h : H ≤ N)
    (ha : Linear N A W) (hA : 0 ≤ A) (hx : 0 ≤ x) (t u : ℝ) :
    ‖average m₀ ψ N W x t u - surface m₀ ψ N H W x t u‖ ≤
      price C D P A b N t u * cap / Real.sqrt (max 1 H:ℕ) := by
  rw [Select.average_eq m₀ ψ hi,surface_eq,surface_eq]
  refine cube_error h (price_nn hC hD hp.one hA _ _ _ _) ?_
  rintro ⟨d,r,e⟩ h₀
  simp only [box,Finset.mem_product,mem_Icc] at h₀
  rw [block,amount,Nat.cast_mul,Nat.cast_mul]
  exact column_bound m₀ ψ hp hC hc hD hm hδ h₀.1.1 h₀.2.1.1 h₀.2.2.1 ha hA hx t u
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open Select (raised joint slot turn multiplierG tag lift)
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
open Select (column surface average)
variable {A : ℝ} {W : ℕ → ℂ}
def Clipping (ε C : ℝ) : Prop :=
  ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b), Select.Suitable m₀ b →
    ∀ {N H : ℕ} {W : ℕ → ℂ} {A x : ℝ}, 1 ≤ N → H ≤ N → Linear N A W → 0 ≤ A → 0 ≤ x →
    ∀ t u : ℝ, ‖average m₀ ψ N W x t u - surface m₀ ψ N H W x t u‖ ≤
      C * b * size t u * A * (N:ℝ)^2 * (N:ℝ)^ε / Real.sqrt (max 1 H:ℕ)
theorem clipping (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ Clipping m₀ ε C := by
  let δ := ε/245
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1/10 := by unfold δ;linarith
  obtain ⟨C,hC,hc⟩ := tone_bound m₀ hδ (by linarith)
  obtain ⟨D,hD,hd⟩ := single_mean m₀ hδ hh
  obtain ⟨J,hJ,hj⟩ := uniform_price hδ
  have ha := cap_nn
  refine ⟨4*C*D*J^49*cap+1,by positivity,?_⟩
  intro b _ ψ hi N H W A x hN h hw hA hx t u
  have hp := hj N (by exact_mod_cast hN)
  refine (clip m₀ ψ hi hp hC hc hD hd hδ h hw hA hx t u).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hv : ((N:ℝ)^(5*δ))^49 = (N:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (by positivity),show 5*δ*(↑(49:ℕ):ℝ) = ε by
      unfold δ;push_cast;ring]
  have hs := size_pos t u
  rw [price,mul_pow J _ 49,hv]
  exact le_trans (le_of_eq (show _ =
    (4*C*D*J^49*cap)*b*size t u*A*(N:ℝ)^2*(N:ℝ)^ε from by ring)) (by gcongr; linarith)
lemma Clipping.total (hc : Clipping m₀ ε C) (hi : Select.Suitable m₀ b)
    (hN : 1 ≤ N) (hw : Linear N A W) (hA : 0 ≤ A) (hx : 0 ≤ x) (t u : ℝ) :
    ‖average m₀ ψ N W x t u‖ ≤ C * b * size t u * A * (N:ℝ)^2 * (N:ℝ)^ε := by
  have hh := hc ψ hi hN (Nat.zero_le N) hw hA hx t u
  simpa [surface] using hh
end GLPrime.Eisen.Quartic.Trim
end
end

-- Progression.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.AP
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable (m₀ : Datum)
variable {x v T C B : ℝ} {q a n : ℕ}
def envelope (q : ℕ) (x T v : ℝ) :=
  Real.exp 1 * (1+squares q (direct m₀ x (T*v)))
lemma cap (ha : a < q) (x T v : ℝ) :
    gauss v * ‖residue q a (direct m₀ x (T*v))‖ ≤
      Band.tail v * envelope m₀ q x T v := by
  have hh : gauss v ≤ Band.tail v * Real.exp 1 := by
    rw [gauss,Band.tail,← Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (|v|-1),sq_abs v]
  rw [envelope,← mul_assoc]
  apply mul_le_mul hh _ (norm_nonneg _) (by unfold Band.tail; positivity)
  have ht : ‖residue q a (direct m₀ x (T*v))‖^2 ≤ squares q (direct m₀ x (T*v)) :=
    single_le_sum (f:=fun r => ‖residue q r (direct m₀ x (T*v))‖^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr ha)
  nlinarith [sq_nonneg (‖residue q a (direct m₀ x (T*v))‖-1)]
lemma one_modulus (hc : ClassBound m₀ (1/4) C) (hC : 0 ≤ C)
    (hq : 0 < q) (hx : 0 ≤ x) (hT : 1 ≤ T) (hn : 1 ≤ n) :
    (∫ v in win n, squares q (direct m₀ x (T*v))) ≤
      8*C*Real.exp (1/4*x)*(q:ℝ)^3*T^3*(n:ℝ)^3 := by
  have ht := zero_lt_one.trans_le hT
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let F (t) := squares q (direct m₀ x t)
  have hv : (∫ v in win n, F (T*v)) ≤ T⁻¹*squareMass m₀ q x (T*n) := by
    simpa only [zero_add,abs_zero,squareMass,F] using
      Band.affine_bound (U:=F) ht (by linarith : 0 < (n:ℝ)) 0 (squares_cont m₀ hq x)
        (fun _ => squares_nn _ _)
  have h₁ : squareMass m₀ q x (T*n) ≤ ∑ j ∈ Icc 1 q, squareMass m₀ j x (T*n) :=
    single_le_sum (f:=fun j => squareMass m₀ j x (T*n))
      (fun _ _ => integral_nonneg fun _ => squares_nn _ _) (mem_Icc.mpr ⟨hq,le_rfl⟩)
  have ht' := one_le_mul_of_one_le_of_one_le hT hn'
  have hk : (1+T*n)^(2+(1:ℝ)/4) ≤ (2*T*n)^3 := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by nlinarith : 1+T*n ≤ 2*T*n) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num))
  have hq'' : (q:ℝ)^(1+(1:ℝ)/4) ≤ (q:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq' (by norm_num)
  refine (hv.trans (mul_le_of_le_one_left (integral_nonneg fun _ => squares_nn _ _)
    (inv_le_one_of_one_le₀ hT))).trans (h₁.trans ((hc q _ x hq (by positivity) hx).trans ?_))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) hq'' (by positivity)
    (by positivity)).trans_eq ?_
  ring
end GLPrime.Eisen.Quartic.AP
end
end

-- Progression.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.AP
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable (m₀ : Datum)
variable {x v T C B : ℝ} {q a n : ℕ}
lemma envelope_cont (hq : 0 < q) (x T : ℝ) :
    Continuous (envelope m₀ q x T) :=
  continuous_const.mul (continuous_const.add
    ((squares_cont m₀ hq x).comp (continuous_const.mul continuous_id)))
lemma envelope_nn (q : ℕ) (x T v : ℝ) : 0 ≤ envelope m₀ q x T v :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (squares_nn _ _))
lemma envelope_integral (hc : ClassBound m₀ (1/4) C) (hC : 0 ≤ C)
    (hq : 0 < q) (hx : 0 ≤ x) (hT : 1 ≤ T) (hn : 1 ≤ n) :
    (∫ v in win n, envelope m₀ q x T v) ≤
      Real.exp 1*(2+8*C)*(q:ℝ)^3*T^3*Real.exp (1/4*x)*(n:ℝ)^3 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : Continuous (fun v => squares q (direct m₀ x (T*v))) :=
    (squares_cont m₀ hq x).comp (continuous_const.mul continuous_id)
  have h₁ : 1 ≤ (q:ℝ)^3*T^3*Real.exp (1/4*x) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq')
      (one_le_pow₀ hT)) (Real.one_le_exp (by positivity))
  have h₂ : (n:ℝ) ≤ (q:ℝ)^3*T^3*Real.exp (1/4*x)*(n:ℝ)^3 :=
    (le_self_pow₀ hn' (by decide : 3 ≠ 0)).trans (le_mul_of_one_le_left (by positivity) h₁)
  have h₃ := one_modulus m₀ hc hC hq hx hT hn
  unfold envelope
  rw [integral_const_mul,integral_add (integrableOn_const (μ:=volume)
    (show volume (win n) ≠ ⊤ from measure_Icc_lt_top.ne)) hh.integrableOn_Icc,
    setIntegral_const,smul_eq_mul,mul_one,Hybrid.win,Real.volume_real_Icc_of_le
      (neg_le_self (Nat.cast_nonneg n))]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) (Real.exp_pos 1).le).trans ?_
  rw [mul_assoc (Real.exp 1),mul_assoc (Real.exp 1),mul_assoc (Real.exp 1),mul_assoc (Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
  linarith only [h₂]
def WaveControl (C : ℝ) : Prop :=
  ∀ (q a : ℕ), 0 < q → a < q → ∀ x T z : ℝ, 0 ≤ x → 1 ≤ T →
    ‖∫ v : ℝ, gauss v * wave (-T*z) v * residue q a (direct m₀ x (T*v))‖ ≤
      C * (q:ℝ)^3 * T^3 * Real.exp (1/4*x)
theorem wave_control : ∃ C, 0 ≤ C ∧ WaveControl m₀ C := by
  obtain ⟨C,hC,h⟩ := all_classes m₀ (by norm_num : 0 < (1:ℝ)/4) (by norm_num)
  have hh := Band.FourierCost_pos
  refine ⟨Band.FourierCost*Real.exp 1*(2+8*C),by positivity,fun q a hq ha x T z hx hT => ?_⟩
  refine le_trans (Band.exponential (envelope_cont m₀ hq x T) (envelope_nn m₀ q x T)
    (by positivity) (fun n hn => envelope_integral m₀ (n:=n) h hC.le hq hx hT hn) ?_) ?_
  · intro v
    rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_of_nonneg (gauss_pos _).le]
    exact cap m₀ ha x T v
  exact le_of_eq (by ring)
end GLPrime.Eisen.Quartic.AP
end
end

-- Progression.Smooth
section
namespace GLPrime.Eisen.Quartic.AP
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed Band MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (m₀ : Datum)
def base (q a : ℕ) (x : ℝ) := restrict q a (direct m₀ x 0)
def arg (x : ℝ) (n : ℕ) := x - Real.log n
def response (q a : ℕ) (x T z : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  gauss v * wave (-T*z) v * restrict q a (direct m₀ x (T*v)) n
def narrow (q a : ℕ) (x T z : ℝ) (n : ℕ) : ℂ :=
  base m₀ q a x n * (mass * gauss (T*(arg x n-z)):ℝ)
variable {q a : ℕ} {x T z C : ℝ}
theorem base_sum (q a : ℕ) (x : ℝ) : Summable (base m₀ q a x) :=
  restrict_sum _ _ (direct_sum m₀ _ _)
theorem phased (q a : ℕ) (x t : ℝ) (n : ℕ) :
    restrict q a (direct m₀ x t) n = base m₀ q a x n * wave (arg x n) t := by
  simp only [base,restrict,direct_eq,phase,ofReal_zero,zero_mul,add_zero,wave,arg,exp_add]
  split
  · rw [show (↑t:ℂ)*I*↑(x-Real.log n) = ↑(x-Real.log n)*I*↑t by ring]
    ring
  simp
theorem response_eq (q a : ℕ) (x T z : ℝ) (n : ℕ) (v : ℝ) :
    response m₀ q a x T z n v = base m₀ q a x n * (gauss v * wave (T*(arg x n-z)) v) := by
  rw [response,phased,wave,wave,wave]
  push_cast
  rw [show (T:ℂ)*(↑(arg x n)-z)*I*v = -↑T*z*I*v+↑(arg x n)*I*(T*v) by ring,exp_add]
  ring
theorem response_int (q a : ℕ) (x T z : ℝ) (n : ℕ) :
    Integrable (response m₀ q a x T z n) := by
  simp_rw [show response m₀ q a x T z n = fun v =>
      base m₀ q a x n * (gauss v * wave (T*(arg x n-z)) v) by ext v; exact response_eq m₀ _ _ _ _ _ _ _]
  apply Integrable.const_mul
  exact gauss_int.ofReal.mul_bdd (wave_cont _).aestronglyMeasurable
    (.of_forall fun v => (wave_norm _ v).le)
theorem response_sum (q a : ℕ) (x T z : ℝ) :
    HasSum (narrow m₀ q a x T z) (∫ v : ℝ,
      gauss v * wave (-T*z) v * residue q a (direct m₀ x (T*v))) := by
  have hs : Summable (fun n => ∫ v : ℝ, ‖response m₀ q a x T z n v‖) := by
    simp_rw [response_eq,norm_mul,wave_norm,mul_one,Complex.norm_of_nonneg (gauss_pos _).le,
      integral_const_mul]
    exact (base_sum m₀ _ _ _).norm.mul_right _
  have h := hasSum_integral_of_summable_integral_norm (response_int m₀ q a x T z) hs
  have h₁ (n) : (∫ v, response m₀ q a x T z n v) = narrow m₀ q a x T z n := by
    simp_rw [response_eq,integral_const_mul,gauss_transform,narrow,ofReal_mul]
  have h₂ (v) : (∑' n, response m₀ q a x T z n v) =
      gauss v * wave (-T*z) v * residue q a (direct m₀ x (T*v)) := by
    simp_rw [response,tsum_mul_left,residue]
  simpa only [h₁,h₂] using h
theorem narrow_bound (h : WaveControl m₀ C) (_hc : 0 ≤ C) (hq : 0 < q) (ha : a < q)
    (hx : 0 ≤ x) (hT : 1 ≤ T) (z : ℝ) :
    ‖∑' n, narrow m₀ q a x T z n‖ ≤ C * (q:ℝ)^3 * T^3 * Real.exp (1/4*x) := by
  rw [(response_sum m₀ q a x T z).tsum_eq]
  exact h q a hq ha x T z hx hT
end
end GLPrime.Eisen.Quartic.AP
namespace GLPrime.Eisen.Quartic.AP
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed Band MeasureTheory Set
noncomputable section
variable (m₀ : Datum)
def blur (T a b y : ℝ) := ∫ v in Ioc (T*y-T*b) (T*y-T*a), gauss v
def blurred (q r : ℕ) (x T a b : ℝ) (n : ℕ) :=
  base m₀ q r x n * (blur T a b (arg x n):ℂ)
variable {q r : ℕ} {x T a b C : ℝ}
theorem blur_eq (hT : 0 ≤ T) (hab : a ≤ b) (y : ℝ) :
    blur T a b y = T * ∫ z in Ioc a b, gauss (T*(y-z)) := by
  have h : T*y-T*b ≤ T*y-T*a := sub_le_sub_left (mul_le_mul_of_nonneg_left hab hT) _
  rw [blur,← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le hab]
  simp_rw [mul_sub]
  rw [← smul_eq_mul T (∫ z in a..b, gauss (T*y-T*z))]
  rw [intervalIntegral.smul_integral_comp_sub_mul]
theorem blur_range (T a b y : ℝ) : blur T a b y ∈ Icc 0 mass := by
  refine ⟨integral_nonneg (fun v => (gauss_pos v).le),?_⟩
  exact setIntegral_le_integral gauss_int (.of_forall fun v => (gauss_pos v).le)
theorem blurred_sum (q r : ℕ) (x T a b : ℝ) : Summable (blurred m₀ q r x T a b) := by
  apply Summable.of_norm_bounded ((base_sum m₀ q r x).norm.mul_right mass)
  intro n
  have h := blur_range T a b (arg x n)
  rw [blurred,norm_mul,Complex.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
def scaled (q r : ℕ) (x T : ℝ) (n : ℕ) (z : ℝ) := (T:ℂ)*narrow m₀ q r x T z n
theorem scaled_int (q r : ℕ) (x T a b : ℝ) (n : ℕ) : IntegrableOn (scaled m₀ q r x T n) (Ioc a b) := by
  have hc : Continuous (scaled m₀ q r x T n) := by unfold scaled narrow gauss; fun_prop
  exact (hc.integrableOn_Icc (a:=a) (b:=b)).mono_set Ioc_subset_Icc_self
theorem scaled_norm (q r : ℕ) (x T a b : ℝ) :
    Summable (fun n => ∫ z in Ioc a b, ‖scaled m₀ q r x T n z‖) := by
  have hm := mass_pos
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => norm_nonneg _)
    _ ((base_sum m₀ q r x).norm.mul_right (|T| *mass*(volume.real (Ioc a b))))
  intro n
  apply le_trans (b := ∫ _z in Ioc a b, ‖base m₀ q r x n‖ * (|T| *mass))
  · apply integral_mono (scaled_int m₀ q r x T a b n).norm (integrableOn_const measure_Ioc_lt_top.ne)
    intro z
    change ‖scaled m₀ q r x T n z‖ ≤ ‖base m₀ q r x n‖ * (|T| *mass)
    rw [scaled,narrow,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,
      Complex.norm_of_nonneg (mul_nonneg hm.le (gauss_pos _).le)]
    have h : gauss (T*(arg x n-z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (T*(arg x n-z))])
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hm.le h) (norm_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
  rw [setIntegral_const,smul_eq_mul]
  exact le_of_eq (by ring)
theorem scaled_eq (hT : 0 ≤ T) (hab : a ≤ b) (q r : ℕ) (x : ℝ) (n : ℕ) :
    (∫ z in Ioc a b, scaled m₀ q r x T n z) = (mass:ℂ)*blurred m₀ q r x T a b n := by
  simp_rw [scaled,narrow,ofReal_mul,integral_const_mul,integral_complex_ofReal,blurred,blur_eq hT hab]
  push_cast
  ring
theorem blurred_price (h : WaveControl m₀ C) (hc : 0 ≤ C) (hq : 0 < q) (hr : r < q)
    (hx : 0 ≤ x) (hT : 1 ≤ T) (hab : a ≤ b) :
    mass * ‖∑' n, blurred m₀ q r x T a b n‖ ≤ (b-a)*C*(q:ℝ)^3*T^4*Real.exp (1/4*x) := by
  have h₀ := zero_le_one.trans hT
  have hi := hasSum_integral_of_summable_integral_norm (scaled_int m₀ q r x T a b)
    (scaled_norm m₀ q r x T a b)
  have he (z) : (∑' n, scaled m₀ q r x T n z) = ↑T * ∑' n, narrow m₀ q r x T z n := by
    simp_rw [scaled,tsum_mul_left]
  simp_rw [scaled_eq m₀ h₀ hab,he] at hi
  rw [← Complex.norm_of_nonneg mass_pos.le,← norm_mul,← tsum_mul_left,hi.tsum_eq]
  apply le_trans (b := ∫ _z in Ioc a b, T * (C * (q:ℝ)^3 * T^3 * Real.exp (1/4*x)))
  · apply norm_integral_le_of_norm_le (integrableOn_const measure_Ioc_lt_top.ne)
    refine .of_forall fun z => ?_
    rw [norm_mul,Complex.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (narrow_bound m₀ h hc hq hr hx hT z) h₀
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hab]
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.AP
end

-- Progression.Boundary
section
namespace GLPrime.Eisen.Quartic.AP
open MeasureTheory Set GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
variable (m₀ : Datum)
def sharp (a b y : ℝ) := if y ∈ Ioc a b then mass else 0
theorem gauss_tail {s : Set ℝ} (hs : MeasurableSet s) {U : ℝ} (hu : 0 < U)
    (h : ∀ v ∈ s, U ≤ |v|) : (∫ v in s, gauss v) ≤ momentCost 1 / U := by
  rw [le_div_iff₀' hu,← integral_const_mul]
  apply le_trans (b := ∫ v in s, majorant 1 v)
  · apply setIntegral_mono_on (gauss_int.const_mul U).integrableOn
      (majorant_int _).integrableOn hs
    intro v hv
    rw [majorant,pow_one]
    exact mul_le_mul_of_nonneg_right ((h v hv).trans (le_add_of_nonneg_left zero_le_one))
      (gauss_pos _).le
  exact setIntegral_le_integral (majorant_int 1) (.of_forall (majorant_nonneg 1))
variable {a b y T δ : ℝ}
theorem smooth_agree (hT : 0 < T) (ha : δ < |y-a|) (hb : δ < |y-b|)
    {v : ℝ} (hv : |v| < T*δ) :
    v ∈ Ioc (T*y-T*b) (T*y-T*a) ↔ y ∈ Ioc a b := by
  have h₁ := abs_lt.mp hv
  have h₂ := mul_lt_mul_of_pos_left ha hT
  have h₃ := mul_lt_mul_of_pos_left hb hT
  rw [mem_Ioc,mem_Ioc,and_comm (a:=a < y)]
  apply and_congr
  · by_cases h : y ≤ b
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₃
      exact iff_of_true (by linarith) h
    rw [abs_of_pos (sub_pos.mpr (not_le.mp h))] at h₃
    exact iff_of_false (by linarith) h
  by_cases h : a < y
  · rw [abs_of_pos (sub_pos.mpr h)] at h₂
    exact iff_of_true (by linarith) h
  rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))] at h₂
  exact iff_of_false (by linarith) h
theorem away (hT : 0 < T) (hδ : 0 < δ) (ha : δ < |y-a|) (hb : δ < |y-b|) :
    |sharp a b y - blur T a b y| ≤ momentCost 1 / (T*δ) := by
  have h₀ := blur_range T a b y
  rw [sharp]
  split
  next hy =>
    rw [abs_of_nonneg (sub_nonneg.mpr h₀.2),blur,mass,
      ← integral_add_compl (s:=Ioc (T*y-T*b) (T*y-T*a)) measurableSet_Ioc gauss_int, add_sub_cancel_left]
    apply gauss_tail measurableSet_Ioc.compl (mul_pos hT hδ)
    exact fun v hv => not_lt.mp fun h => hv ((smooth_agree hT ha hb h).mpr hy)
  next hy =>
    rw [zero_sub,abs_neg,abs_of_nonneg h₀.1]
    apply gauss_tail measurableSet_Ioc (mul_pos hT hδ)
    exact fun v hv => not_lt.mp fun h => hy ((smooth_agree hT ha hb h).mp hv)
def edge (δ a y : ℝ) := if |y-a| ≤ δ then mass else 0
theorem edge_nn (δ a y : ℝ) : 0 ≤ edge δ a y := by
  rw [edge]; split
  · exact mass_pos.le
  exact le_rfl
theorem smooth_diff (hT : 0 < T) (hδ : 0 < δ) (a b y : ℝ) :
    |sharp a b y - blur T a b y| ≤ momentCost 1 / (T*δ) + edge δ a y + edge δ b y := by
  have hm := mass_pos
  have h₀ : 0 ≤ momentCost 1 / (T*δ) := div_nonneg (momentCost_nn _) (by positivity)
  have hh : |sharp a b y - blur T a b y| ≤ mass := by
    have h := blur_range T a b y
    rw [sharp]
    split <;> exact abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
  rcases le_or_gt |y-a| δ with ha|ha
  · rw [edge,ite_eq_left ha]
    linarith [edge_nn δ b y]
  rcases le_or_gt |y-b| δ with hb|hb
  · rw [show edge δ b y = mass from ite_eq_left hb]
    linarith [edge_nn δ a y]
  exact (away hT hδ ha hb).trans ((le_add_of_nonneg_right (edge_nn _ _ _)).trans
    (le_add_of_nonneg_right (edge_nn _ _ _)))
end
end GLPrime.Eisen.Quartic.AP
namespace GLPrime.Eisen.Quartic.AP
open Finset Band
noncomputable section
variable (m₀ : Datum)
def slab (a b : ℝ) := Icc ⌈a⌉₊ ⌊b⌋₊
theorem mem_slab {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) :
    n ∈ slab a b ↔ a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b := by
  rw [slab,mem_Icc,Nat.ceil_le,Nat.le_floor_iff hb]
theorem slab_card {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ b) :
    ((slab a b).card:ℝ) ≤ b-a+1 := by
  rw [slab,Nat.card_Icc]
  rcases le_total ⌈a⌉₊ (⌊b⌋₊+1) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le hb,Nat.le_ceil a]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  linarith
def close (δ x a : ℝ) := slab (Real.exp (x-a-δ)) (Real.exp (x-a+δ))
variable {δ x a b : ℝ}
theorem near_mem {n : ℕ} (hn : 0 < n) (h : |arg x n-a| ≤ δ) : n ∈ close δ x a := by
  unfold arg at h
  have hp : 0 < (n:ℝ) := by positivity
  rw [close,mem_slab (Real.exp_pos _).le,← Real.le_log_iff_exp_le hp,← Real.log_le_iff_le_exp hp]
  exact ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩
theorem close_card (hd : 0 < δ) (hd' : δ ≤ 1) (ha : -1 ≤ a) (x : ℝ) :
    ((close δ x a).card:ℝ) ≤ 2*Real.exp 2*Real.exp x*δ + 1 := by
  apply (slab_card (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith :
    x-a-δ ≤ x-a+δ))).trans
  have h₁ : Real.exp (x-a+δ) ≤ Real.exp 2 * Real.exp x := by
    rw [← Real.exp_add,Real.exp_le_exp]; linarith
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*δ)) (Real.exp_pos (x-a+δ)).le
  rw [← Real.exp_add,show x-a+δ+-2*δ = x-a-δ by ring] at h₂
  linarith [mul_le_mul_of_nonneg_right h₁ hd.le]
theorem base_zero (q r : ℕ) (x : ℝ) : base m₀ q r x 0 = 0 := by
  simp [base,restrict,direct_zero]
theorem base_cap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ) (x : ℝ) (n : ℕ),
      ‖base m₀ q r x n‖ ≤ C * Real.exp ((1/200-1/2)*x) := by
  obtain ⟨C,hC,h⟩ := direct_price m₀ (by norm_num : (0:ℝ) < 1/200) (1/200-1/2)
  refine ⟨C,hC,fun q r x n => ?_⟩
  rcases Nat.eq_zero_or_pos n with he|hp
  · rw [he,base_zero,norm_zero]; positivity
  apply (restrict_bound q r (direct m₀ x 0) n).trans
  simpa only [sub_self,Real.rpow_zero,mul_one] using h x 0 n hp
theorem base_full :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ) (x : ℝ),
      ∑' n, ‖base m₀ q r x n‖ ≤ C * Real.exp ((1/2+1/200)*x) := by
  obtain ⟨C,hC,h⟩ := direct_price m₀ (by norm_num : (0:ℝ) < 1/400) (1/2+1/200)
  have hs := Band.decay_sum (by norm_num : (0:ℝ) < 1/400)
  refine ⟨C * Band.decayCost (1/400),mul_nonneg hC (decayCost_nn _),fun q r x => ?_⟩
  rw [Band.decayCost,mul_right_comm,← tsum_mul_left]
  apply (base_sum m₀ _ _ _).norm.tsum_le_tsum _ (hs.mul_left _)
  intro n
  rcases Nat.eq_zero_or_pos n with he|hp
  · rw [he,base_zero,norm_zero]
    exact mul_nonneg (by positivity) (decay_nn _ _)
  apply (restrict_bound q r (direct m₀ x 0) n).trans
  simpa only [Band.decay,show (1:ℝ)/400-1/2-(1/2+1/200) = -1-1/400 by norm_num] using h x 0 n hp
end
end GLPrime.Eisen.Quartic.AP
namespace GLPrime.Eisen.Quartic.AP
open Finset Band GLPrime.Smooth GLPrime.Smooth.Smoothed Complex
noncomputable section
variable (m₀ : Datum)
def span (x : ℝ) := Real.exp (x/20)
def pad (x : ℝ) := Real.exp (-x/40)
def pay (x : ℝ) := Real.exp (12/25*x)
theorem pad_pos (x : ℝ) : 0 < pad x := Real.exp_pos _
theorem span_pos (x : ℝ) : 0 < span x := Real.exp_pos _
theorem pay_pos (x : ℝ) : 0 < pay x := Real.exp_pos _
theorem pad_le {x : ℝ} (hx : 0 ≤ x) : pad x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
theorem span_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ span x := Real.one_le_exp (by linarith)
def edgeLoss (q r : ℕ) (x a : ℝ) (n : ℕ) :=
  ‖base m₀ q r x n‖ * edge (pad x) a (arg x n)
def bulkLoss (q r : ℕ) (x : ℝ) (n : ℕ) :=
  ‖base m₀ q r x n‖ * (momentCost 1/(span x * pad x))
theorem bulk_price :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ) (x : ℝ),
      Summable (bulkLoss m₀ q r x) ∧ ∑' n, bulkLoss m₀ q r x n ≤ C * pay x := by
  obtain ⟨D,hD,h⟩ := base_full m₀
  have hm := momentCost_nn 1
  refine ⟨D*momentCost 1,by positivity,fun q r x => ⟨(base_sum m₀ _ _ _).norm.mul_right _,?_⟩⟩
  unfold bulkLoss span pad
  rw [tsum_mul_right]
  apply (mul_le_mul_of_nonneg_right (h q r x) (by positivity)).trans_eq
  rw [← Real.exp_add,show D * Real.exp ((1/2+1/200)*x) *
      (momentCost 1/Real.exp (x/20 + -x/40)) =
    D*momentCost 1 * (Real.exp ((1/2+1/200)*x) / Real.exp (x/20 + -x/40)) by ring,
    ← Real.exp_sub,pay]
  congr 2
  ring
theorem edge_zero (q r : ℕ) (x a : ℝ) (n : ℕ) (hn : n ∉ close (pad x) x a) :
    edgeLoss m₀ q r x a n = 0 := by
  rcases Nat.eq_zero_or_pos n with he|hp
  · simp [edgeLoss,he,base_zero]
  rw [edgeLoss,edge,ite_eq_right (mt (near_mem hp) hn),mul_zero]
theorem edge_times {x : ℝ} (hx : 0 ≤ x) :
    (2*Real.exp 2*Real.exp x*pad x+1)*Real.exp ((1/200-1/2)*x) ≤
      (2*Real.exp 2+1)*pay x := by
  have h₁ : Real.exp x*pad x*Real.exp ((1/200-1/2)*x) = pay x := by
    rw [pad,pay,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have h₂ : Real.exp ((1/200-1/2)*x) ≤ pay x := Real.exp_le_exp.mpr (by linarith)
  linarith only [h₂,congrArg (fun s => 2*Real.exp 2*s) h₁]
theorem edge_price :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ) (x a : ℝ), 0 ≤ x → -1 ≤ a →
      Summable (edgeLoss m₀ q r x a) ∧ ∑' n, edgeLoss m₀ q r x a n ≤ C * pay x := by
  obtain ⟨D,hD,h⟩ := base_cap m₀
  have hm := mass_pos
  refine ⟨D*mass*(2*Real.exp 2+1),by positivity,fun q r x a hx ha => ?_⟩
  have hs := edge_zero m₀ q r x a
  refine ⟨summable_of_ne_finset_zero hs,?_⟩
  rw [tsum_eq_sum hs]
  apply le_trans (b := ∑ _ ∈ close (pad x) x a, D * Real.exp ((1/200-1/2)*x)*mass)
  · apply sum_le_sum
    intro n _
    refine mul_le_mul (h q r x n) ?_ (edge_nn _ _ _) (by positivity)
    rw [edge]; split <;> first | exact le_rfl | exact hm.le
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (close_card (pad_pos _) (pad_le hx) ha x)
    (by positivity)).trans
  have ht := mul_le_mul_of_nonneg_left (edge_times hx) (by positivity : 0 ≤ D*mass)
  linarith only [ht]
end
end GLPrime.Eisen.Quartic.AP
end

-- Progression.Sharp
section
namespace GLPrime.Eisen.Quartic.AP
open GLPrime.Smooth GLPrime.Smooth.Smoothed Complex
noncomputable section
variable (m₀ : Datum)
def select (q r : ℕ) (x a b : ℝ) (n : ℕ) :=
  base m₀ q r x n * (sharp a b (arg x n):ℂ)
theorem select_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ) (x a b : ℝ), 0 ≤ x → -1 ≤ a → a ≤ b →
      ‖(∑' n, select m₀ q r x a b n) - ∑' n, blurred m₀ q r x (span x) a b n‖ ≤ C * pay x := by
  obtain ⟨D,hD,hd⟩ := edge_price m₀
  obtain ⟨B,hB,hb⟩ := bulk_price m₀
  refine ⟨B+D+D,by positivity,fun q r x a b hx ha hab => ?_⟩
  have hs : Summable (select m₀ q r x a b) := by
    apply Summable.of_norm_bounded ((base_sum m₀ q r x).norm.mul_right mass)
    intro n
    rw [select,norm_mul,sharp]
    split
    · rw [Complex.norm_of_nonneg mass_pos.le]
    rw [ofReal_zero,norm_zero,mul_zero]
    exact mul_nonneg (norm_nonneg _) mass_pos.le
  have hu := blurred_sum m₀ q r x (span x) a b
  obtain ⟨h₁,h₁'⟩ := hb q r x
  obtain ⟨h₂,h₂'⟩ := hd q r x a hx ha
  obtain ⟨h₃,h₃'⟩ := hd q r x b hx (ha.trans hab)
  rw [← hs.tsum_sub hu]
  apply (norm_tsum_le_tsum_norm (hs.sub hu).norm).trans
  refine le_trans (b := ∑' n, (bulkLoss m₀ q r x n + edgeLoss m₀ q r x a n + edgeLoss m₀ q r x b n)) ?_ ?_
  · apply (hs.sub hu).norm.tsum_le_tsum _ ((h₁.add h₂).add h₃)
    intro n
    simp only [select,blurred,← mul_sub,norm_mul,← ofReal_sub,norm_real,Real.norm_eq_abs,
      edgeLoss,bulkLoss,← mul_add]
    exact mul_le_mul_of_nonneg_left (smooth_diff (span_pos _) (pad_pos _) a b _) (norm_nonneg _)
  rw [(h₁.add h₂).tsum_add h₃,h₁.tsum_add h₂]
  linarith only [h₁',h₂',h₃']
theorem span_power {x : ℝ} (hx : 0 ≤ x) : (span x)^4 * Real.exp (1/4*x) ≤ pay x := by
  rw [span,pay,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith
theorem select_price :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ), 0 < q → r < q →
      ∀ (x a b : ℝ), 0 ≤ x → -1 ≤ a → a ≤ b → b ≤ 0 →
        ‖∑' n, select m₀ q r x a b n‖ ≤ C * (q:ℝ)^3 * pay x := by
  obtain ⟨D,hD,hd⟩ := select_error m₀
  obtain ⟨B,hB,hb⟩ := wave_control m₀
  have hm := mass_pos
  refine ⟨D+B/mass,by positivity,fun q r hq hr x a b hx ha hab hb' => ?_⟩
  have hy : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hl := pay_pos x
  have hp := blurred_price m₀ hb hB hq hr hx (span_ge hx) hab
  have hv := hd q r x a b hx ha hab
  rw [add_mul,add_mul]
  apply (norm_le_norm_sub_add _ (∑' n, blurred m₀ q r x (span x) a b n)).trans
  apply add_le_add (hv.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hD (one_le_pow₀ hy)) hl.le))
  rw [← mul_le_mul_iff_right₀ hm]
  apply hp.trans
  rw [mul_assoc _ ((span x)^4)]
  apply le_trans (b := 1 * B * (q:ℝ)^3 * pay x)
  · have h₀ := span_pos x
    gcongr
    · linarith
    · exact span_power hx
  exact le_of_eq (by field_simp)
end
end GLPrime.Eisen.Quartic.AP
namespace GLPrime.Eisen.Quartic.AP
open Finset Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
variable (m₀ : Datum)
def rate : ℝ := 12/25
theorem rate_pos : 0 < rate := by norm_num [rate]
variable {N m n b : ℕ}
theorem log_le_two (hN : 0 < N) (hb : N ≤ b) (hb' : b ≤ 2*N) :
    -1 ≤ Real.log N - Real.log b ∧ Real.log N - Real.log b ≤ 0 := by
  have hn : 0 < (N:ℝ) := by positivity
  have h : (N:ℝ) ≤ b := by exact_mod_cast hb
  have hp := hn.trans_le h
  have hq : (b:ℝ) ≤ 2*N := by exact_mod_cast hb'
  have hl := (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans
    (show (b:ℝ)/N - 1 ≤ 1 from sub_le_iff_le_add.mpr
      ((div_le_iff₀ hn).mpr (by linarith)))
  rw [Real.log_div hp.ne' hn.ne'] at hl
  exact ⟨by linarith,sub_nonpos.mpr (Real.log_le_log hn h)⟩
theorem arg_mem (hn : 0 < n) (hm : 0 < m) (hb : 0 < b) (x : ℝ) :
    arg x n ∈ Set.Ioc (x-Real.log b) (x-Real.log m) ↔ n ∈ Ico m b := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  rw [arg,Set.mem_Ioc,sub_lt_sub_iff_left,sub_le_sub_iff_left,
    Real.log_lt_log_iff hn' hb',Real.log_le_log_iff hm' hn',Nat.cast_lt,Nat.cast_le,mem_Ico,and_comm]
theorem select_eq (q r : ℕ) (x : ℝ) (hm : 0 < m) (hb : 0 < b) :
    (∑' n, select m₀ q r x (x-Real.log b) (x-Real.log m) n) =
      (∑ n ∈ Ico m b, base m₀ q r x n) * mass := by
  rw [tsum_eq_sum (s:=Ico m b),sum_mul]
  · apply sum_congr rfl
    intro n hn
    have hp := hm.trans_le (mem_Ico.mp hn).1
    rw [select,sharp,ite_eq_left ((arg_mem hp hm hb x).mpr hn)]
  intro n hn
  rcases Nat.eq_zero_or_pos n with h|hp
  · rw [h,select,base_zero,zero_mul]
  rw [select,sharp,ite_eq_right (mt (arg_mem hp hm hb x).mp hn),ofReal_zero,mul_zero]
theorem direct_interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ), 0 < q → r < q →
      ∀ N m b : ℕ, 0 < N → N ≤ m → m ≤ b → b ≤ 2*N →
        ‖∑ n ∈ Ico m b, base m₀ q r (Real.log N) n‖ ≤ C * (q:ℝ)^3 * (N:ℝ)^rate := by
  obtain ⟨D,hD,h⟩ := select_price m₀
  have hp := mass_pos
  refine ⟨D/mass,by positivity,fun q r hq hr N m b hN hm hb h₂ => ?_⟩
  have hm' := hN.trans_le hm
  have hb' := hm'.trans_le hb
  have ht := h q r hq hr _ _ _ (Real.log_natCast_nonneg N)
    (log_le_two hN (hm.trans hb) h₂).1
    (sub_le_sub_left (Real.log_le_log (by positivity : (0:ℝ) < m) (Nat.cast_le.mpr hb)) _)
    (log_le_two hN hm (hb.trans h₂)).2
  rw [select_eq m₀ q r _ hm' hb',norm_mul,Complex.norm_of_nonneg hp.le] at ht
  rw [← mul_le_mul_iff_left₀ hp]
  apply ht.trans_eq
  rw [pay,Real.rpow_def_of_pos (by positivity : 0 < (N:ℝ)),rate,mul_comm (Real.log N)]
  field_simp
end
end GLPrime.Eisen.Quartic.AP
end

-- Progression.Unweight
section
namespace GLPrime.Eisen.Quartic.AP
open Finset Complex Band GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
variable (m₀ : Datum)
theorem monotone_sum (g : ℕ → ℂ) (f : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n) {C : ℝ}
    (hf : 0 ≤ f m) (hs : ∀ i ∈ Icc m n, ∀ j ∈ Icc i n, f i ≤ f j)
    (h : ∀ i ∈ Icc m n, ‖∑ k ∈ Ico i n, g k‖ ≤ C) :
    ‖∑ k ∈ Ico m n, (f k:ℂ)*g k‖ ≤ f n * C := by
  rcases hm.eq_or_lt with he|he
  · subst n
    simpa using mul_nonneg hf ((norm_nonneg _).trans (h m (by simp)))
  have h₁ : ∀ i ∈ Icc (m+1) n, ∀ j ∈ Icc i n, f i - f m ≤ f j - f m := by
    intro i hi j hj
    exact sub_le_sub_right (hs i (Icc_subset_Icc (Nat.le_succ _) le_rfl hi) j hj) _
  have ht := monotone_sum g (fun i => f i - f m) he (sub_nonneg.mpr
    (hs m (mem_Icc.mpr ⟨le_rfl,hm⟩) (m+1) (mem_Icc.mpr ⟨Nat.le_succ _,he⟩))) h₁
    (fun i hi => h i (Icc_subset_Icc (Nat.le_succ _) le_rfl hi))
  have eq : (∑ k ∈ Ico m n, (f k:ℂ)*g k) =
      (f m:ℂ) * (∑ k ∈ Ico m n, g k) + ∑ k ∈ Ico (m+1) n, (↑(f k-f m):ℂ)*g k := by
    rw [sum_eq_sum_Ico_succ_bot he,sum_eq_sum_Ico_succ_bot he g,mul_add, add_assoc,mul_sum,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by push_cast; ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_of_nonneg hf]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h m (mem_Icc.mpr ⟨le_rfl,hm⟩)) hf) ht).trans_eq
    (by ring)
termination_by n-m
decreasing_by omega
def unscale (N k : ℕ) := Real.exp ((Real.log N-Real.log k)^2 / 2) / mass
def basic (n : ℕ) := coeff m₀ n * raw n
def term (q r : ℕ) := restrict q r (basic m₀)
theorem unscale_eq (N q r k : ℕ) :
    (unscale N k:ℂ) * base m₀ q r (Real.log N) k = term m₀ q r k := by
  have hm : (mass:ℂ) ≠ 0 := ofReal_ne_zero.mpr mass_pos.ne'
  have e : Real.exp ((Real.log N-Real.log k)^2 / 2) * gauss (Real.log N-Real.log k) = 1 := by
    rw [gauss,← Real.exp_add,show ∀ x : ℝ, x^2/2 + -(1/2)*x^2 = 0 by intro; ring,Real.exp_zero]
  rw [base,term,restrict,restrict]
  split
  · rw [direct,sample_one,unscale,basic,wave,ofReal_zero,mul_zero,exp_zero,mul_one,ofReal_div]
    have he := congrArg Complex.ofReal e
    rw [ofReal_mul,ofReal_one] at he
    field_simp
    linear_combination coeff m₀ k * raw k * he
  rw [mul_zero]
theorem unscale_pos (N n : ℕ) : 0 < unscale N n := div_pos (Real.exp_pos _) mass_pos
theorem unscale_top {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) (hn' : n ≤ 2*N) :
    unscale N n ≤ Real.exp 1 / mass := by
  obtain ⟨hl,hu⟩ := log_le_two hN hn hn'
  apply div_le_div_of_nonneg_right _ mass_pos.le
  apply Real.exp_le_exp.mpr
  nlinarith
theorem unscale_mono {N i j : ℕ} (hN : 0 < N) (hi : N ≤ i) (hj : i ≤ j) :
    unscale N i ≤ unscale N j := by
  have hn : 0 < (N:ℝ) := by positivity
  have hh := Real.log_le_log hn (Nat.cast_le.mpr hi)
  have ht := Real.log_le_log (hn.trans_le (Nat.cast_le.mpr hi)) (Nat.cast_le.mpr hj)
  apply div_le_div_of_nonneg_right _ mass_pos.le
  apply Real.exp_le_exp.mpr
  nlinarith
end
end GLPrime.Eisen.Quartic.AP
namespace GLPrime.Eisen.Quartic.AP
open Finset Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
variable (m₀ : Datum)
theorem unweighted_interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℕ), 0 < q → r < q →
      ∀ N b : ℕ, 0 < N → N ≤ b → b ≤ 2*N →
        ‖∑ n ∈ Ico N b, term m₀ q r n‖ ≤ C * (q:ℝ)^3 * (N:ℝ)^rate := by
  obtain ⟨D,hD,h⟩ := direct_interval m₀
  have hp := mass_pos
  refine ⟨Real.exp 1 / mass * D,by positivity,fun q r hq hr N b hN hb h₂ => ?_⟩
  simp_rw [← unscale_eq m₀ N]
  apply (monotone_sum _ (unscale N) hb (unscale_pos _ _).le
    (fun _ hi _ hj => unscale_mono hN (mem_Icc.mp hi).1 (mem_Icc.mp hj).1)
    (fun m hm => h q r hq hr N m b hN (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 h₂)).trans
  exact (mul_le_mul_of_nonneg_right (unscale_top hN hb h₂) (by positivity)).trans_eq (by ring)
def APBound (C : ℝ) : Prop :=
  ∀ (q r : ℕ), 0 < q → r < q → ∀ N : ℕ,
    ‖∑ n ∈ range N, term m₀ q r n‖ ≤ C * (q:ℝ)^3 * (N:ℝ)^rate
theorem term_zero (q r : ℕ) : term m₀ q r 0 = 0 := by simp [term,restrict,basic]
theorem power_progression : ∃ C : ℝ, 0 ≤ C ∧ APBound m₀ C := by
  obtain ⟨D,hD,h⟩ := unweighted_interval m₀
  let ρ := (3/4:ℝ)^rate
  have h₀ : 0 < ρ := by unfold ρ; positivity
  have h₁ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) rate_pos
  let C := D / (1-ρ)
  have hc : 0 ≤ C := div_nonneg hD (sub_nonneg.mpr h₁.le)
  have hC : C*ρ+D=C := by
    have he : C*(1-ρ)=D := div_mul_cancel₀ D (sub_pos.mpr h₁).ne'
    linarith
  refine ⟨C,hc,fun q r hq hr N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hn : N ≤ 1
    · interval_cases N
      · rw [range_zero,sum_empty,norm_zero]; positivity
      rw [range_one,sum_singleton,term_zero,norm_zero]; positivity
    let m := (N+1)/2
    have hm : 0 < m := by unfold m; omega
    have hm' : m < N := by unfold m; omega
    have ht : N ≤ 2*m := by unfold m; omega
    have hs : (m:ℝ) ≤ 3/4*(N:ℝ) := by
      have he : 4*m ≤ 3*N := by unfold m; omega
      have he' : (4:ℝ)*m ≤ 3*N := by exact_mod_cast he
      linarith
    have hρ : (m:ℝ)^rate ≤ ρ * (N:ℝ)^rate := by
      rw [show ρ = (3/4:ℝ)^rate from rfl,← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hs rate_pos.le
    have hy := Real.rpow_le_rpow (by positivity : 0 ≤ (m:ℝ))
      (Nat.cast_le.mpr hm'.le) rate_pos.le
    rw [← sum_range_add_sum_Ico _ hm'.le]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((ih m hm').trans (mul_le_mul_of_nonneg_left hρ (by positivity)))
      ((h q r hq hr m N hm hm'.le ht).trans
        (mul_le_mul_of_nonneg_left hy (by positivity)))).trans_eq
    linear_combination ((q:ℝ)^3 * (N:ℝ)^rate) * hC
end
end GLPrime.Eisen.Quartic.AP
namespace GLPrime.Eisen.Quartic.AP
open Finset
noncomputable section
variable (m₀ : Datum)
def Period (q : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ⦃m n⦄, m ≡ n [MOD q] → f m = f n
variable {q : ℕ} {C B : ℝ} {f : ℕ → ℂ}
theorem classes (hq : 0 < q) (hf : Period q f) (g : ℕ → ℂ) (n : ℕ) :
    f n * g n = ∑ r ∈ range q, f r * restrict q r g n := by
  rw [sum_eq_single_of_mem (n % q) (mem_range.mpr (Nat.mod_lt n hq))]
  · rw [restrict,ite_eq_left rfl,hf (show n ≡ n % q [MOD q] from (Nat.mod_mod n q).symm)]
  intro i _ hi
  rw [restrict,ite_eq_right (Ne.symm hi),mul_zero]
theorem periodic_prefix (h : APBound m₀ C) (hq : 0 < q) (hf : Period q f)
    (hb : ∀ n, ‖f n‖ ≤ B) (N : ℕ) :
    ‖∑ n ∈ range N, f n * basic m₀ n‖ ≤ C * B * (q:ℝ)^4 * (N:ℝ)^rate := by
  have hB := (norm_nonneg _).trans (hb 0)
  simp_rw [classes hq hf (basic m₀)]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _r ∈ range q, B * (C * (q:ℝ)^3 * (N:ℝ)^rate))
  · apply sum_le_sum
    intro r hr
    rw [norm_mul]
    exact mul_le_mul (hb r) (h q r hq (mem_range.mp hr) N) (norm_nonneg _) hB
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)
def variation (g : ℕ → ℂ) (N : ℕ) :=
  ‖g (N-1)‖ + ∑ n ∈ range (N-1), ‖g (n+1) - g n‖
theorem by_parts {N : ℕ} (hh : ∀ m ≤ N, ‖∑ n ∈ range m, f n‖ ≤ C) (g : ℕ → ℂ) :
    ‖∑ n ∈ range N, f n * g n‖ ≤ C * variation g N := by
  have h := sum_range_by_parts' f g N
  simp only [smul_eq_mul] at h
  rw [h,variation,mul_add,mul_sum]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right (hh _ le_rfl) (norm_nonneg _))
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hh _ (by have := mem_range.mp hn; omega)) (norm_nonneg _)
theorem weighted_sum (h : APBound m₀ C) (hC : 0 ≤ C) (hq : 0 < q) (hf : Period q f)
    (hb : ∀ n, ‖f n‖ ≤ B) (g : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ range N, f n * basic m₀ n * g n‖ ≤ C * B * (q:ℝ)^4 * (N:ℝ)^rate * variation g N := by
  have hB := (norm_nonneg _).trans (hb 0)
  apply by_parts (f:=fun n => f n * basic m₀ n)
  intro m hm
  exact (periodic_prefix m₀ h hq hf hb m).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm) rate_pos.le)
      (by positivity))
end
end GLPrime.Eisen.Quartic.AP
end

-- Dual.Decay
section
namespace GLPrime.Eisen.Quartic.Dual
open Complex Finset Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Classical Topology
noncomputable section
variable (m₀ : Datum)
def dualLength (x t : ℝ) := Real.exp x * (1+|t|)^3
def terms (a : Fin (2+1) → ℕ) (x t : ℝ) (n : ℕ) :=
  coeff m₀ n * sample (transform a) x t n
theorem length_pos (x t : ℝ) : 0 < dualLength x t := by unfold dualLength; positivity
theorem interpolate {p C Y : ℝ} (hC : 0 ≤ C) (hY : 0 < Y) (h : p ≤ C)
    (h' : p ≤ C*Y) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    p ≤ C * Y^δ := by
  rcases le_total Y 1 with h₁|h₁
  · apply h'.trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hY h₁ hδ')
  exact h.trans (le_mul_of_one_le_right hC (Real.one_le_rpow h₁ hδ))
variable {D : ℕ} {a : Fin (2+1) → ℕ} {α : ℝ}
theorem kernel_price (ha : ∀ i, a i ≤ 24*D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t : ℝ, ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ‖kernel (transform a) (x-Real.log n) t‖ ≤ B * (dualLength x t/n)^δ := by
  obtain ⟨C,hC,h⟩ := kernel_right a ha
  refine ⟨max C (momentCost 0),hC.trans (le_max_left _ _),fun x t n hn δ hδ hδ' => ?_⟩
  have hm : 0 < dualLength x t / n := div_pos (length_pos _ _) (by positivity)
  apply interpolate (hC.trans (le_max_left _ _)) hm
    ((kernel_mid a _ _).trans (le_max_right _ _)) _ hδ hδ'
  apply (h _ _).trans
  apply le_trans (b := C * (dualLength x t / n))
  · rw [dualLength,Real.exp_sub,Real.exp_log (by positivity : 0 < (n:ℝ))]
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le
theorem terms_price (ha : ∀ i, a i ≤ 24*D) (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t : ℝ, ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ‖terms m₀ a x t n‖ ≤ B * dualLength x t ^ δ * (n:ℝ)^(2*α-1/2-δ) := by
  obtain ⟨C,hC,h⟩ := kernel_price ha
  obtain ⟨D,hD,hf⟩ := div_price hα
  refine ⟨D^2*C,by positivity,fun x t n hn δ hδ hδ' => ?_⟩
  have hm := length_pos x t
  have hp : 0 < (n:ℝ) := by positivity
  rw [terms,sample,norm_mul,norm_mul,norm_raw hn]
  apply (mul_le_mul ((coeff_bound m₀ n).trans
    (pow_le_pow_left₀ (tauD_nn _) (hf n) 2))
    (mul_le_mul_of_nonneg_left (h x t n hn δ hδ hδ') (by positivity : 0 ≤ (n:ℝ)^(-(1/2):ℝ))) (by positivity)
      (by positivity)).trans
  rw [Real.div_rpow hm.le hp.le,mul_pow,Real.rpow_sub hp,Real.rpow_sub hp,
    Real.rpow_neg hp.le,mul_comm (2:ℝ) α,Real.rpow_mul hp.le,Real.rpow_two]
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.Dual
end

-- Dual.Setup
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
def sign (neg : Bool) : ℤ := if neg then -1 else 1
def diff (neg : Bool) (A B : ℕ) : ℤ := (A:ℤ) - sign neg * B
def matchAt (b v : ℕ) (neg : Bool) (A B : ℕ) :=
  A.Coprime b ∧ B.Coprime b ∧ A.Coprime v ∧ (v:ℤ) ∣ diff neg A B
theorem match_cast (v : ℕ) (neg : Bool) (A B : ℕ) :
    ((sign neg:ℤ):ZMod v)*B = (A:ZMod v) ↔ (v:ℤ) ∣ diff neg A B := by
  rw [diff,← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rfl
theorem match_coprime {b A B : ℕ} {neg : Bool} (h : matchAt b v neg A B) :
    B.Coprime v := by
  have hu := (ZMod.isUnit_iff_coprime A v).mpr h.2.2.1
  rw [← (match_cast v neg A B).mpr h.2.2.2] at hu
  exact (ZMod.isUnit_iff_coprime B v).mp (isUnit_of_mul_isUnit_right hu)
structure Slot where
  d : ℕ
  r : ℕ
  b : ℕ
  i : ℕ
  l : ℕ
def active (s : Slot) (neg : Bool) (v : ℕ) (a : ℕ × ℕ) :=
  matchAt s.b v neg (s.l*a.1) (s.i*a.2)
structure Mark (s : Slot) where
  val : ℤ → ℕ → ℕ → ℂ
  norm : ∀ z n v, ‖val z n v‖ ≤ 1
  change : ∀ z {n k v w}, n ≡ k [MOD s.b] → v ≡ w [MOD s.b*s.r] → val z n v = val z k w
def arch (m₀ : Datum) (p : Bool) := Adjoint.params m₀.k p
lemma arch_bound (m₀ : Datum) (p : Bool) (i : Fin 3) : arch m₀ p i ≤ 24*(m₀.k+1) :=
  Adjoint.params_bound _ _ _
lemma terms_eq (m₀ : Datum) (p : Bool) (x t : ℝ) :
    terms m₀ (arch m₀ p) x t = Select.dualTerm m₀ p x t := by
  funext n
  rw [terms,coeff_eq,Select.dualTerm,Delta.dualAt,Delta.terms]
  rfl
lemma terms_sum (m₀ : Datum) (p : Bool) (x t : ℝ) :
    Summable (terms m₀ (arch m₀ p) x t) := by
  rw [terms_eq]
  exact Select.dual_sum m₀ p x t
def center (d i b v : ℕ) (x : ℝ) := 3*Real.log ((v*b:ℕ):ℝ) - (x-Real.log (d*i))
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Rescale
section
namespace GLPrime.Eisen.Quartic.Dual
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed Finset
open scoped Classical ComplexConjugate
noncomputable section
def Slot.Valid (s : Slot) : Prop := 0 < s.d ∧ 0 < s.r ∧ 0 < s.b ∧ 0 < s.i ∧ 0 < s.l
def Slot.step (s : Slot) := s.d*s.b*s.r
def Slot.pt (s : Slot) (Q : ℝ) (v : ℕ) := (s.step:ℝ)*v/Q
def Slot.box (s : Slot) (L Q : ℝ) := Icc 1 ⌊L*Q / s.step⌋₊
def amp (ω y : ℝ) : ℂ := (y:ℂ)^2 * wave ω (Real.log y)
def focal (s : Slot) (j : ℕ) (M y : ℝ) :=
  Real.log M + 3*Real.log y - 3*Real.log ((s.d:ℝ)*s.r) + Real.log ((s.d:ℝ)*j)
def dualTerm (m₀ : Datum) (s : Slot) (p : Bool) (j : ℕ) (M y t : ℝ) :=
  terms m₀ (arch m₀ p) (focal s j M y) (-t)
structure Frame where
  data : Datum
  s : Slot
  color : Mark s
  p : Bool
  p' : Bool
  neg : Bool
  M : ℝ
  L : ℝ
  ω : ℝ
  t : ℝ
  u : ℝ
namespace Frame
variable (f : Frame)
def source (y : ℝ) := product (dualTerm f.data f.s f.p f.s.i f.M y f.t)
  (dualTerm f.data f.s f.p' f.s.l f.M y f.u)
def model (y : ℝ) (a : ℕ × ℕ) := amp f.ω y * f.source y a
def delta (m n : ℕ) := diff f.neg (f.s.l*m) (f.s.i*n)
def ink (m n v : ℕ) := f.color.val (f.delta m n/v) n v
lemma ink_norm (m n v : ℕ) : ‖f.ink m n v‖ ≤ 1 := f.color.norm _ _ _
def cell (Q : ℝ) (v : ℕ) (a : ℕ × ℕ) :=
  if active f.s f.neg v a then f.ink a.1 a.2 v * f.model (f.s.pt Q v) a else 0
def sumV (Q : ℝ) (a : ℕ × ℕ) := ∑ v ∈ f.s.box f.L Q, f.cell Q v a
def value (Q : ℝ) := ∑' a, f.sumV Q a
theorem source_sum (y : ℝ) : Summable (f.source y) :=
  product_sum (terms_sum f.data f.p _ _) (terms_sum f.data f.p' _ _)
theorem cell_sum (Q : ℝ) (v : ℕ) : Summable (f.cell Q v) := by
  let y := f.s.pt Q v
  let g := fun a => f.model y a
  have hg : Summable g := (f.source_sum y).mul_left (amp f.ω y)
  apply Summable.of_norm_bounded hg.norm
  intro a
  rw [cell]; split
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (f.ink_norm _ _ _)
  rw [norm_zero]; exact norm_nonneg _
theorem sumV_sum (Q : ℝ) : Summable (f.sumV Q) :=
  summable_sum (fun v _ => f.cell_sum Q v)
end Frame
variable {s : Slot} {Q L M x : ℝ} {v : ℕ}
theorem Slot.Valid.step_pos (hs : s.Valid) : 0 < s.step :=
  Nat.mul_pos (Nat.mul_pos hs.1 hs.2.2.1) hs.2.1
theorem Slot.step_mul (s : Slot) (v : ℕ) : s.step * v = s.d*(v*s.b*s.r) := by
  unfold Slot.step; ring
theorem Slot.Valid.pt_pos (hs : s.Valid) (hq : 0 < Q) (hv : 0 < v) : 0 < s.pt Q v := by
  have := hs.step_pos
  unfold Slot.pt; positivity
theorem Slot.Valid.mem_box (hs : s.Valid) (hL : 0 ≤ L) (hq : 0 < Q) :
    v ∈ s.box L Q ↔ 0 < v ∧ s.pt Q v ≤ L := by
  have := hs.step_pos
  rw [Slot.box,mem_Icc,Nat.le_floor_iff (by positivity),le_div_iff₀' (by positivity),
    Slot.pt,div_le_iff₀ hq]
  rfl
theorem Slot.Valid.in_box (hs : s.Valid) (hL : 0 ≤ L) (hq : 0 < Q) :
    v ∈ s.box L Q ↔ 0 < v ∧ s.d*(v*s.b*s.r) ≤ ⌊L*Q⌋₊ := by
  rw [hs.mem_box hL hq,Slot.pt,div_le_iff₀ hq,← Slot.step_mul,Nat.le_floor_iff (by positivity),
    Nat.cast_mul]
theorem focal_center (hs : s.Valid) (hq : 0 < Q) (hv : 0 < v) (he : M=Q^3/Real.exp x)
    (j : ℕ) : focal s j M (s.pt Q v) = center s.d j s.b v x := by
  have hd := hs.1
  have hb := hs.2.2.1
  have hr := hs.2.1
  rw [focal,center,he,Slot.pt,Slot.step]
  push_cast
  rw [Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_div (by positivity) hq.ne',Real.log_mul (by positivity : ((s.d:ℝ)*s.b*s.r) ≠ 0)
      (by positivity : (v:ℝ) ≠ 0),Real.log_mul (by positivity : ((s.d:ℝ)*s.b) ≠ 0)
      (by positivity : (s.r:ℝ) ≠ 0),Real.log_mul (by positivity : (s.d:ℝ) ≠ 0)
      (by positivity : (s.b:ℝ) ≠ 0),Real.log_mul (by positivity : (s.d:ℝ) ≠ 0)
      (by positivity : (s.r:ℝ) ≠ 0),Real.log_mul (by positivity : (v:ℝ) ≠ 0)
      (by positivity : (s.b:ℝ) ≠ 0)]
  push_cast
  ring
end
end GLPrime.Eisen.Quartic.Dual
end

-- Dual.Surface
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open scoped ComplexConjugate
noncomputable section
structure Sized (f : Frame) (B : ℝ) : Prop where
  large : 2 ≤ B
  valid : f.s.Valid
  length : 1 ≤ f.M
  low : 1 ≤ f.L
  high : f.L ≤ B
  d : (f.s.d:ℝ) ≤ B
  r : (f.s.r:ℝ) ≤ B
  b : (f.s.b:ℝ) ≤ B
  i : (f.s.i:ℝ) ≤ B
  l : (f.s.l:ℝ) ≤ B
  t : 1+|f.t| ≤ B
  u : 1+|f.u| ≤ B
  freq : |f.ω| ≤ B
  center_cost : momentCost 0 ≤ B
  slope_cost : momentCost 1 ≤ B
structure Scale (f : Frame) (B Q : ℝ) : Prop extends Sized f B where
  q : 1 ≤ Q
  ratio : f.M ≤ B*Q
def profile (f : Frame) (p : Bool) (j : ℕ) (t y : ℝ) (n : ℕ) :=
  Smoothed.kernel (transform (arch f.data p)) (focal f.s j f.M y - Real.log n) (-t)
def plain (f : Frame) (y : ℝ) (m n : ℕ) :=
  wave f.ω (Real.log y) * (conj (f.profile f.p f.s.i f.t y m) * f.profile f.p' f.s.l f.u y n)
def surface (f : Frame) (y : ℝ) (m n : ℕ) := (y:ℂ)^2 * f.plain y m n
variable {f : Frame} {B Q y z : ℝ}
theorem profile_eq (f : Frame) (p : Bool) (j : ℕ) (t y : ℝ) (n : ℕ) :
    dualTerm f.data f.s p j f.M y t n = AP.basic f.data n * f.profile p j t y n := by
  rw [dualTerm,terms,sample,AP.basic,profile,mul_assoc]
theorem model_eq (f : Frame) (y : ℝ) (m n : ℕ) :
    f.model y (m,n) = conj (AP.basic f.data m) * AP.basic f.data n * f.surface y m n := by
  simp only [model,source,product,profile_eq,map_mul,amp,surface,plain]
  ring
theorem Sized.one (h : f.Sized B) : 1 ≤ B := one_le_two.trans h.large
theorem Sized.pos (h : f.Sized B) : 0 < B := zero_lt_one.trans_le h.one
theorem Sized.L_pos (h : f.Sized B) : 0 < f.L := zero_lt_one.trans_le h.low
theorem Sized.M_pos (h : f.Sized B) : 0 < f.M := zero_lt_one.trans_le h.length
theorem Scale.Q_pos (h : f.Scale B Q) : 0 < Q := zero_lt_one.trans_le h.q
theorem Sized.step (h : f.Sized B) : (f.s.step:ℝ) ≤ B^3 := by
  rw [Slot.step,Nat.cast_mul,Nat.cast_mul,pow_succ,sq]
  exact mul_le_mul (mul_le_mul h.d h.b (by positivity) h.pos.le) h.r (by positivity)  (mul_nonneg h.pos.le h.pos.le)
theorem Sized.profile_bound (h : f.Sized B) (p : Bool) (j : ℕ) (t y : ℝ) (n : ℕ) :
    ‖f.profile p j t y n‖ ≤ B := (kernel_mid _ _ _).trans h.center_cost
theorem Sized.plain_bound (h : f.Sized B) (y : ℝ) (m n : ℕ) :
    ‖f.plain y m n‖ ≤ B^2 := by
  rw [plain,norm_mul,wave_norm,one_mul,norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul (h.profile_bound _ _ _ _ _) (h.profile_bound _ _ _ _ _) (norm_nonneg _) h.pos.le
theorem Sized.surface_bound (h : f.Sized B) (hy : 0 ≤ y) (hy' : y ≤ f.L) (m n : ℕ) :
    ‖f.surface y m n‖ ≤ B^4 := by
  rw [surface,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs,show B^4 = B^2*B^2 by ring]
  exact mul_le_mul (pow_le_pow_left₀ hy (hy'.trans h.high) 2) (h.plain_bound _ _ _)
    (norm_nonneg _) (sq_nonneg _)
theorem Sized.profile_y (h : f.Sized B) (p : Bool) {t : ℝ} (ht : 1+|t| ≤ B) (j n : ℕ) (y z : ℝ) :
    ‖f.profile p j t y n - f.profile p j t z n‖ ≤ 3*B^2*|Real.log y-Real.log z| := by
  apply (GLPrime.Smooth.Dual.kernel_change (arch f.data p) (arch_bound f.data p) _ _ (-t)).trans
  have he : focal f.s j f.M y - Real.log n - (focal f.s j f.M z - Real.log n) =
      3*(Real.log y-Real.log z) := by unfold focal; ring
  rw [abs_neg,he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have hm := momentCost_nn 1
  have hp := h.pos
  apply le_trans (b := B*(3*|Real.log y-Real.log z|)*B)
  · gcongr
    exact h.slope_cost
  exact le_of_eq (by ring)
theorem Sized.profile_n (h : f.Sized B) (p : Bool) {t : ℝ} (ht : 1+|t| ≤ B) (j m n : ℕ) (y : ℝ) :
    ‖f.profile p j t y m - f.profile p j t y n‖ ≤ B^2*|Real.log m-Real.log n| := by
  apply (GLPrime.Smooth.Dual.kernel_change (arch f.data p) (arch_bound f.data p) _ _ (-t)).trans
  rw [abs_neg,sub_sub_sub_cancel_left,abs_sub_comm (Real.log n)]
  have hm := momentCost_nn 1
  have hp := h.pos
  apply le_trans (b := B*|Real.log m-Real.log n| * B)
  · gcongr
    exact h.slope_cost
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped ComplexConjugate
noncomputable section
variable {f : Frame} {B y z : ℝ}
theorem Sized.plain_change (h : f.Sized B) (m n : ℕ) (y z : ℝ) :
    ‖f.plain y m n - f.plain z m n‖ ≤ B^6 * |Real.log y - Real.log z| := by
  have hp := h.pos
  let L := |Real.log y-Real.log z|
  have hL : 0 ≤ L := abs_nonneg _
  rw [plain,plain]
  apply (GLPrime.Smooth.Dual.product_change).trans
  rw [wave_norm,one_mul]
  apply le_trans (b := (B*(3*B^2*L) + (3*B^2*L)*B) + B*L*(B*B))
  · apply add_le_add
    · apply (GLPrime.Smooth.Dual.product_change).trans
      rw [RCLike.norm_conj,← map_sub,RCLike.norm_conj]
      exact add_le_add
        (mul_le_mul (h.profile_bound _ _ _ _ _) (h.profile_y _ h.u _ _ y z) (norm_nonneg _) hp.le)
        (mul_le_mul (h.profile_y _ h.t _ _ y z) (h.profile_bound _ _ _ _ _) (norm_nonneg _)
          (by positivity))
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul ((GLPrime.Smooth.Dual.wave_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_right h.freq hL))
      (mul_le_mul (h.profile_bound _ _ _ _ _) (h.profile_bound _ _ _ _ _) (norm_nonneg _) hp.le)
      (by positivity) (by positivity)
  rw [show B*(3*B^2*L)+(3*B^2*L)*B+B*L*(B*B) = 7*B^3*L by ring]
  have h₁ : (7:ℝ) ≤ B^3 := (by norm_num : (7:ℝ) ≤ 2^3).trans
    (pow_le_pow_left₀ (by norm_num) h.large 3)
  apply mul_le_mul_of_nonneg_right _ hL
  rw [show B^6 = B^3*B^3 by ring]
  gcongr
theorem Sized.surface_change_le (h : f.Sized B) (m n : ℕ)
    (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ f.L) :
    ‖f.surface y m n - f.surface z m n‖ ≤ B^8 * |y-z| := by
  have hp := h.pos
  have hz' := hz.trans h.high
  have h₁ : y * |Real.log y - Real.log z| ≤ |y-z| := by
    rcases hy.eq_or_lt with he|he
    · rw [← he,zero_mul]; exact abs_nonneg _
    exact GLPrime.Smooth.Dual.log_dist he hyz
  rw [surface,surface]
  apply GLPrime.Smooth.Dual.product_change.trans
  rw [norm_pow,norm_real,Real.norm_eq_abs,sq_abs,← ofReal_pow,← ofReal_pow,
      ← ofReal_sub,norm_real,Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_of_nonneg
      (show 0 ≤ y+z by linarith)]
  apply le_trans (b := B * B^6 * |y-z| + |y-z| * (2*B) * B^2)
  · apply add_le_add
    · apply (mul_le_mul_of_nonneg_left (h.plain_change m n y z) (sq_nonneg _)).trans
      rw [show y^2 * (B^6 * |Real.log y - Real.log z|) =
        y * B^6 * (y * |Real.log y - Real.log z|) by ring]
      gcongr
      linarith
    rw [mul_comm (y+z)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : y+z ≤ 2*B) (abs_nonneg _))
      (h.plain_bound _ _ _) (norm_nonneg _) (by positivity)
  have h₂ : 2*B^3 ≤ B^7 := by
    apply le_trans (b:=B*B^3)
    · gcongr; exact h.large
    rw [← pow_succ']; exact pow_le_pow_right₀ h.one (by decide)
  have h₃ : B^7 + 2*B^3 ≤ B^8 := by
    rw [show B^8 = B * B^7 by ring]
    nlinarith [mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ B^7)]
  convert mul_le_mul_of_nonneg_right h₃ (abs_nonneg (y-z)) using 1
  ring
theorem Sized.surface_n (h : f.Sized B) (m n k : ℕ) (hy : 0 ≤ y) (hy' : y ≤ f.L) :
    ‖f.surface y m n - f.surface y m k‖ ≤ B^5 * |Real.log n - Real.log k| := by
  have hp := h.pos
  rw [surface,surface,← mul_sub,plain,plain,← mul_sub,← mul_sub,norm_mul,norm_pow,norm_real,
    Real.norm_eq_abs,sq_abs,norm_mul,wave_norm,one_mul,norm_mul,RCLike.norm_conj]
  apply (mul_le_mul (pow_le_pow_left₀ hy (hy'.trans h.high) 2) (mul_le_mul
    (h.profile_bound _ _ _ _ _) (h.profile_n _ h.u _ _ _ _) (norm_nonneg _) hp.le)
    (by positivity) (by positivity)).trans_eq
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Variation
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
def clip (f : Frame) (y : ℝ) (m n : ℕ) :=
  if 0 < y ∧ y ≤ f.L then f.surface y m n else 0
def climb (f : Frame) (B y : ℝ) :=
  if y ≤ f.L then B^8 * max 0 y else B^8 * f.L + B^4
variable {f : Frame} {B y z : ℝ}
theorem Sized.climb_nn (h : f.Sized B) (y : ℝ) : 0 ≤ f.climb B y := by
  have := h.L_pos
  rw [climb]; split <;> positivity
theorem Sized.climb_cap (h : f.Sized B) (y : ℝ) : f.climb B y ≤ B^10 := by
  have hp := h.pos
  have h₁ : B^8 * f.L + B^4 ≤ B^10 := by
    have he := mul_le_mul_of_nonneg_left h.high (show 0 ≤ B^8 by positivity)
    have hm := mul_le_mul_of_nonneg_right h.large (show 0 ≤ B^9 by positivity)
    linarith only [he,hm,pow_le_pow_right₀ h.one (by decide : 4 ≤ 9)]
  rw [climb]
  split
  next hy =>
    exact (mul_le_mul_of_nonneg_left (max_le h.L_pos.le hy)
      (by positivity : 0 ≤ B^8)).trans ((le_add_of_nonneg_right (by positivity)).trans h₁)
  exact h₁
theorem Sized.climb_mono (h : f.Sized B) : Monotone (f.climb B) := by
  intro x y hxy
  rw [climb,climb]
  by_cases hy : y ≤ f.L
  · rw [ite_eq_left (hxy.trans hy),ite_eq_left hy]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hxy) (by positivity)
  rw [ite_eq_right hy]
  split
  next hx =>
    exact (mul_le_mul_of_nonneg_left (max_le h.L_pos.le hx)
      (by positivity : 0 ≤ B^8)).trans (le_add_of_nonneg_right (by positivity))
  exact le_rfl
theorem Sized.clip_bound (h : f.Sized B) (m n : ℕ) (y : ℝ) :
    ‖f.clip y m n‖ ≤ B^4 := by
  rw [clip]
  split
  next hy => exact h.surface_bound hy.1.le hy.2 _ _
  rw [norm_zero]; positivity
theorem clip_left (f : Frame) (hy : y ≤ f.L) (m n : ℕ) :
    f.clip y m n = f.surface (max 0 y) m n := by
  rw [clip]
  by_cases h : 0 < y
  · rw [ite_eq_left ⟨h,hy⟩,max_eq_right h.le]
  rw [ite_eq_right (fun e => h e.1),max_eq_left (le_of_not_gt h)]
  simp [surface]
theorem Sized.clip_le (h : f.Sized B) (m n : ℕ) (hy : y ≤ z) :
    ‖f.clip y m n - f.clip z m n‖ ≤ f.climb B z - f.climb B y := by
  rw [climb,climb]
  by_cases hz : z ≤ f.L
  · rw [ite_eq_left hz,ite_eq_left (hy.trans hz),clip_left _ (hy.trans hz),clip_left _ hz,
      ← mul_sub]
    have hm := max_le_max (le_refl (0:ℝ)) hy
    have hh := h.surface_change_le m n (le_max_left _ _) hm (max_le h.L_pos.le hz)
    rwa [abs_of_nonpos (sub_nonpos.mpr hm),neg_sub] at hh
  rw [ite_eq_right hz,show f.clip z m n = 0 from ite_eq_right (fun he => hz he.2),sub_zero]
  split
  next hy' =>
    apply (h.clip_bound _ _ _).trans
    linarith only [mul_le_mul_of_nonneg_left (max_le h.L_pos.le hy')
      (show 0 ≤ B^8 by positivity)]
  rw [show f.clip y m n = 0 from ite_eq_right (by grind),norm_zero,sub_self]
theorem Sized.clip_change (h : f.Sized B) (m n : ℕ) (y z : ℝ) :
    ‖f.clip y m n - f.clip z m n‖ ≤ |f.climb B y - f.climb B z| := by
  rcases le_total y z with h₀|h₀
  · rw [abs_sub_comm]
    exact (h.clip_le _ _ h₀).trans (le_abs_self _)
  rw [norm_sub_rev]
  exact (h.clip_le _ _ h₀).trans (le_abs_self _)
theorem Sized.clip_n (h : f.Sized B) (m n k : ℕ) (y : ℝ) :
    ‖f.clip y m n - f.clip y m k‖ ≤ B^5 * |Real.log n - Real.log k| := by
  rw [clip,clip]
  split
  next hy => exact h.surface_n _ _ _ hy.1.le hy.2
  have := h.pos
  rw [sub_self,norm_zero]; positivity
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
theorem sum_steps {g : ℕ → ℝ} (hm : Monotone g ∨ Antitone g)
    {C : ℝ} (hl : ∀ n, 0 ≤ g n) (hu : ∀ n, g n ≤ C) (N : ℕ) :
    ∑ n ∈ range N, |g (n+1) - g n| ≤ C := by
  rcases hm with hm|hm
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ _))),sum_range_sub]
    exact (sub_le_self _ (hl 0)).trans (hu _)
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hm (Nat.le_succ _))),sum_neg_distrib,
    sum_range_sub,neg_sub]
  exact (sub_le_self _ (hl _)).trans (hu 0)
theorem log_mono : Monotone (fun n : ℕ => Real.log n) := by
  intro i j h
  rcases Nat.eq_zero_or_pos i with he|hi
  · simpa [he] using Real.log_natCast_nonneg j
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)
theorem log_steps (N : ℕ) :
    ∑ n ∈ range N, |Real.log (↑(n+1:ℕ)) - Real.log n| = Real.log N := by
  have hh (n : ℕ) : 0 ≤ Real.log (↑(n+1:ℕ)) - Real.log n := sub_nonneg.mpr (log_mono (Nat.le_succ _))
  simp_rw [abs_of_nonneg (hh _)]
  rw [sum_range_sub (fun n : ℕ => Real.log n)]
  simp
variable {f : Frame} {B : ℝ}
theorem Sized.line_var (h : f.Sized B) {y : ℕ → ℝ} (hy : Monotone y ∨ Antitone y)
    (m N : ℕ) :
    AP.variation (fun n => f.clip (y n) m n) N ≤ B^11 * (1 + Real.log N) := by
  have hp := h.pos
  have hm : Monotone (f.climb B ∘ y) ∨ Antitone (f.climb B ∘ y) :=
    hy.imp h.climb_mono.comp h.climb_mono.comp_antitone
  have hs := sum_steps hm (fun _ => h.climb_nn _) (fun _ => h.climb_cap _) (N-1)
  have ht (n : ℕ) (_ : n ∈ range (N-1)) :
      ‖f.clip (y (n+1)) m (n+1) - f.clip (y n) m n‖ ≤
        |(f.climb B ∘ y) (n+1) - (f.climb B ∘ y) n| +
        B^5 * |Real.log (↑(n+1:ℕ)) - Real.log n| :=
    (norm_sub_le_norm_sub_add_norm_sub _ (f.clip (y n) m (n+1)) _).trans
      (add_le_add (h.clip_change _ _ _ _) (h.clip_n _ _ _ _))
  apply (add_le_add (h.clip_bound _ _ _) (sum_le_sum ht)).trans
  rw [sum_add_distrib,← mul_sum,log_steps]
  have hh : B^4 + B^10 ≤ B^11 := by
    linarith only [pow_le_pow_right₀ h.one (by decide : 4 ≤ 10),
      mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ B^10)]
  have he := mul_le_mul (pow_le_pow_right₀ h.one (by decide : 5 ≤ 11))
    (log_mono (Nat.sub_le N 1)) (Real.log_natCast_nonneg _) (by positivity)
  rw [← add_assoc,mul_add,mul_one]
  exact add_le_add ((add_le_add le_rfl hs).trans hh) he
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Shifts
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex
open scoped Classical
noncomputable section
open Select (mu mu_small sum_shared)
variable (f : Frame)
def base (g : ℕ) := g * (f.s.i*f.s.l) * (f.s.b*f.s.r)
def period (z : ℤ) (g : ℕ) := z.natAbs * f.base g * f.s.b
def admissible (m n g v : ℕ) :=
  (f.s.l*m).Coprime f.s.b ∧ (f.s.i*n).Coprime f.s.b ∧
    v.Coprime f.s.i ∧ v.Coprime f.s.l ∧ g ∣ v
def factor (z : ℤ) (m n g v : ℕ) : ℂ :=
  if f.admissible m n g v then f.color.val z n v else 0
def reduced (z : ℤ) (m g n : ℕ) :=
  (f.delta m n / z % (f.base g:ℤ)).toNat
def mask (z : ℤ) (m g n : ℕ) :=
  if z ∣ f.delta m n then f.factor z m n g (f.reduced z m g n) else 0
theorem factor_norm (z : ℤ) (m n g v : ℕ) : ‖f.factor z m n g v‖ ≤ 1 := by
  rw [factor]; split
  · exact f.color.norm _ _ _
  simp
theorem mask_norm (z : ℤ) (m g n : ℕ) : ‖f.mask z m g n‖ ≤ 1 := by
  rw [mask]; split
  · exact f.factor_norm _ _ _ _ _
  simp
variable {f} {m n k g v w : ℕ} {z : ℤ}
theorem factor_period (hn : n ≡ k [MOD f.s.b]) (hv : v ≡ w [MOD f.base g]) :
    f.factor z m n g v = f.factor z m k g w := by
  have hi := hv.of_dvd (show f.s.i ∣ f.base g from
    ((dvd_mul_right _ _).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
  have hl := hv.of_dvd (show f.s.l ∣ f.base g from
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
  have hg := hv.dvd_iff (show g ∣ f.base g from (dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hr := f.color.change z hn (hv.of_dvd (show f.s.b*f.s.r ∣ f.base g from dvd_mul_left _ _))
  simp only [factor,admissible,Nat.coprime_iff_gcd_eq_one,(hn.mul_left f.s.i).gcd_eq,
    hi.gcd_eq,hl.gcd_eq,hg,hr]
theorem delta_congr (hn : n ≡ k [MOD f.period z g]) :
    f.delta m n ≡ f.delta m k [ZMOD z * f.base g] := by
  have hh := Int.natCast_modEq_iff.mpr
    (hn.of_dvd (show z.natAbs * f.base g ∣ f.period z g from dvd_mul_right _ _))
  rw [Nat.cast_mul,Int.natCast_natAbs] at hh
  have hd : z * (f.base g:ℤ) ∣ |z| * (f.base g:ℤ) :=
    mul_dvd_mul (by rcases le_total 0 z with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]) dvd_rfl
  simp only [delta,diff,Nat.cast_mul]
  exact (((hh.of_dvd hd).mul_left _).mul_left _).sub_left _
theorem mask_period (hz : z ≠ 0) (f : Frame) (m g : ℕ) :
    AP.Period (f.period z g) (f.mask z m g) := by
  intro n k hn
  have hd := delta_congr (m:=m) hn
  have he := (hd.of_mul_right _).dvd_iff
  simp only [mask,he]
  split
  · next hk =>
      have hu : (f.delta m n / z) ≡ (f.delta m k / z) [ZMOD (f.base g:ℤ)] := by
        apply Int.ModEq.mul_left_cancel' hz
        rwa [Int.mul_ediv_cancel_of_dvd (he.mpr hk), Int.mul_ediv_cancel_of_dvd hk]
      apply factor_period (hn.of_dvd (dvd_mul_left _ _))
      rw [show f.reduced z m g n = f.reduced z m g k from congrArg Int.toNat hu]
  rfl
theorem mask_eq (hz : z ≠ 0) (hd : f.delta m n = z*v) (g : ℕ) :
    f.mask z m g n = f.factor z m n g v := by
  rw [mask,ite_eq_left (show z ∣ f.delta m n from ⟨v,hd⟩)]
  apply factor_period (Nat.ModEq.refl _)
  rw [reduced,hd,Int.mul_ediv_cancel_left _ hz,← Int.natCast_emod,Int.toNat_natCast]
  exact Nat.mod_modEq _ _
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped Classical ComplexConjugate
noncomputable section
open Select (mu mu_small sum_shared)
variable (f : Frame)
def line (Q : ℝ) (z : ℤ) (m n : ℕ) :=
  (f.s.step:ℝ) * ((f.delta m n:ℝ) / z) / Q
def strip (Q : ℝ) (z : ℤ) (m g n : ℕ) :=
  f.mask z m g n * AP.basic f.data n * f.clip (f.line Q z m n) m n
theorem line_mono (Q : ℝ) (z : ℤ) (m : ℕ) :
    Monotone (f.line Q z m) ∨ Antitone (f.line Q z m) := by
  let a := (f.s.step:ℝ) * (f.s.l*m) / z / Q
  let b := -(f.s.step:ℝ) * (sign f.neg:ℝ) * f.s.i / z / Q
  have h (n : ℕ) : f.line Q z m n = a + b*n := by
    unfold a b line delta diff
    push_cast
    ring
  rcases le_total 0 b with hb|hb
  · left; intro i j hle
    rw [h,h]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hb) _
  right; intro i j hle
  rw [h,h]
  exact add_le_add_right (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hle) hb) _
variable {f} {Q B : ℝ} {m n g v : ℕ} {z w : ℤ}
theorem line_eq (hz : z ≠ 0) (hd : f.delta m n = z*w) (Q : ℝ) :
    f.line Q z m n = (f.s.step:ℝ)*w/Q := by
  rw [line,hd,Int.cast_mul,mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hz)]
theorem line_pt (hz : z ≠ 0) (hd : f.delta m n = z*v) (Q : ℝ) :
    f.line Q z m n = f.s.pt Q v := by
  rw [line_eq hz hd,Int.cast_natCast,Slot.pt]
theorem Scale.shift_exists (h : f.Scale B Q) (hz : z ≠ 0)
    (hd : z ∣ f.delta m n) (ht : 0 < f.line Q z m n ∧ f.line Q z m n ≤ f.L) :
    ∃ v ∈ f.s.box f.L Q, f.delta m n = z*v := by
  obtain ⟨w,hw⟩ := hd
  have hp : 0 < w := by
    rw [line_eq hz hw] at ht
    have := h.valid.step_pos
    have := h.Q_pos
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Int.cast_nonpos.mpr hn)) h.Q_pos.le)) ht.1
  have hd : f.delta m n = z*w.toNat := by rw [Int.toNat_of_nonneg hp.le,hw]
  rw [line_pt hz hd] at ht
  exact ⟨_,(h.valid.mem_box h.L_pos.le h.Q_pos).mpr ⟨by omega,ht.2⟩,hd⟩
theorem Scale.strip_eq (h : f.Scale B Q) (hz : z ≠ 0) (m g n : ℕ) :
    conj (AP.basic f.data m) * f.strip Q z m g n =
    ∑ v ∈ f.s.box f.L Q, if f.delta m n = z*v then
      f.factor (f.delta m n/v) m n g v * f.model (f.s.pt Q v) (m,n) else 0 := by
  by_cases he : ∃ v ∈ f.s.box f.L Q, f.delta m n = z*v
  · obtain ⟨v,hv,hd⟩ := he
    have ht := (h.valid.mem_box h.L_pos.le h.Q_pos).mp hv
    have hj : f.delta m n/v = z := by rw [hd,Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr ht.1.ne')]
    rw [sum_eq_single_of_mem v hv,hj,ite_eq_left hd,strip,mask_eq hz hd,line_pt hz hd,
      clip,ite_eq_left (And.intro (h.valid.pt_pos h.Q_pos ht.1) ht.2),model_eq]
    · ring
    intro k _ hk
    apply ite_eq_right
    exact fun h' => hk (Int.ofNat_inj.mp (mul_left_cancel₀ hz (h'.symm.trans hd)))
  push Not at he
  rw [sum_eq_zero (fun v hv => ite_eq_right (he v hv)),strip,mask,clip]
  split
  · next hd =>
      split
      · next ht =>
          obtain ⟨v,hv,hd'⟩ := h.shift_exists hz hd ht
          exact (he _ hv hd').elim
      simp
  simp
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

end Ogp01AnglesFixedProof
end SignedDelta
