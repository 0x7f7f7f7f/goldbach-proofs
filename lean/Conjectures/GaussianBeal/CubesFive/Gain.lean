import Conjectures.GaussianBeal.CubesFive.Local
import Conjectures.GaussianBeal.CubesFive.GainRates
import Conjectures.GaussianBeal.CubesFive.Plans2
import Conjectures.GaussianBeal.CubesFive.Plans4

/-
SPDX-License-Identifier: Apache-2.0
Adapt the payments of Refute0a4b01de0dd7c530b244b99b.Columns and
Goldbach.FctBalanced.Payment to the new square profiles.
-/
noncomputable section

namespace CubesFive.Q2
open Real MeasureTheory OrderTriple OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open Neighbours (linearRead amount_read segment_read)
open SquareProfile (cost row Chart)
open scoped Classical Matrix BigOperators

def Gain (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ (w : ℝ) (A : Flag), 0 ≤ w ∧ A.pivot (row t) ≠ 0 ∧
    VBound p.val (A.slope (row t)) 0 ∧
    ∀ F : Jets.Fontaine p, Column.PayQB F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p]) .D w
      (Energy.RQB .D * g + Shape.square.penalty A*w)

def Net (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) :=
  Gain p t (g + |padVal t|/2)

def Earnings {ι : Type} [Fintype ι] (p : Nat.Primes) (t : ι → PadicAlgCl p.val) (g : ℝ) :=
  ∃ d : ι → ℝ, (∀ i, Net p (t i) (d i)) ∧ g ≤ ∑ i, d i

variable {p : Nat.Primes} {z : PadicAlgCl p.val} {s c d g g' : ℝ}

lemma Gain.mono (h : Gain p z g) (le : g' ≤ g) : Gain p z g' := by
  obtain ⟨w,A,hw,hp,hv,h⟩ := h
  refine ⟨w,A,hw,hp,hv,fun F => ?_⟩
  have he := add_le_add_left (mul_le_mul_of_nonneg_left le (Energy.mass_posQB .D).le)
    (Shape.square.penalty A*w)
  exact ⟨(h F).plan.map fun P => P.restrict he, fun x hx hc hw =>
    ⟨he.trans ((h F).upper x hx hc hw).1,he.trans ((h F).upper x hx hc hw).2⟩⟩

lemma Net.mono (h : Net p z g) (le : g' ≤ g) : Net p z g' :=
  Gain.mono h (add_le_add_left le _)

lemma Gain.net (h : Gain p z g) (hv : VExact p.val z 0) : Net p z g := by
  rw [Net,show padVal z = 0 from hv.log_eq,abs_zero,zero_div,add_zero]
  exact h

lemma Gain.adjust (h : Gain p z g) (hv : VExact p.val z c) : Net p z (g-|c|/2) := by
  rw [Net,show padVal z = c from hv.log_eq,sub_add_cancel]
  exact h

theorem income_eq (s w c d : ℝ) (hd : d ≤ c) :
    income s w c d = amount 1 (39/35) (one w c) + amount (39/35) (75/35) (two w c d)
      + amount (75/35) 3 (one w c) - s*w := by
  have hv (a b : ℝ) : amount a b (two w c d) =
      cut a b w d + cut a b w (2*c-d) - (log b-log a)*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log a) (log b) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show (log b-log a) * w = ∫ _t in log a..log b, w by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu (a b : ℝ) : amount a b (one w c) = cut a b w c - (log b - log a)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log b - log a)*(w/2) = ∫ _t in log a..log b, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  rw [hv,hu,hu,income,log_one]
  ring

lemma income_scale (s w c d x : ℝ) (hx : 0 ≤ x) :
    income s (x*w) (x*c) (x*d) = x*income s w c d := by
  unfold income
  rw [show 2*(x*c)-x*d=x*(2*c-d) by ring,cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx,
    cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx]
  ring

lemma rate {a b : ℝ} (h : Chart (p:=p) z s c d) (hc : 0 ≤ c)
    (ha : a ≤ 1) (hd : c*a ≤ d)
    (hg : ∃ w : ℝ, 0 ≤ w ∧ 214/195*b ≤ income s w 1 a) : Gain p z (c*b) := by
  obtain ⟨A,rfl,hp,hj⟩ := h.change le_rfl hd
  obtain ⟨w,hw,he⟩ := hg
  have hcw := mul_nonneg hc hw
  refine ⟨c*w,A,hcw,hp,hj.val.mono hc,fun F => .iso (one_seg F hj.val.coe _ _ _)
    (two_seg F hj.val.coe (deriv_val F hj) hc hcw _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  have h := mul_le_mul_of_nonneg_left he hc
  rw [← income_scale _ _ _ _ _ hc,mul_one,income_eq _ _ _ _ (mul_le_of_le_one_right hc ha)] at h
  rw [Energy.R_valQB]
  linarith only [h]

lemma loss (h : Chart (p:=p) z s c d) (hc : 0 ≤ c) (hd : d ≤ 0) :
    Gain p z (42/107*d) := by
  obtain ⟨A,rfl,hp,hj⟩ := h.change hc (show -(-d) ≤ d by linarith)
  refine ⟨0,A,le_rfl,hp,hj.val,fun F => .iso (one_seg F hj.val.coe _ _ _)
    (two_seg F hj.val.coe (deriv_val F hj) le_rfl le_rfl _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  rw [Energy.R_valQB,amount,amount,amount]
  rw [zero_two (by norm_num) (by norm_num) (neg_nonneg.mpr hd)]
  norm_num [one] <;> linarith

lemma short80 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.8 ≤ d) :
    Gain p z (c*0.36248) :=
  rate h hc (by norm_num : (0.8:ℝ) ≤ 1) hd rawShort80

lemma short75 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.75 ≤ d) :
    Gain p z (c*0.349) :=
  rate h hc (by norm_num : (0.75:ℝ) ≤ 1) hd rawShort75

lemma short72 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.72 ≤ d) :
    Gain p z (c*0.3405) :=
  rate h hc (by norm_num : (0.72:ℝ) ≤ 1) hd rawShort72

lemma short70 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.7 ≤ d) :
    Gain p z (c*0.334) :=
  rate h hc (by norm_num : (0.7:ℝ) ≤ 1) hd rawShort70

lemma short50 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.5 ≤ d) :
    Gain p z (c*0.271) :=
  rate h hc (by norm_num : (0.5:ℝ) ≤ 1) hd rawShort50

lemma long60 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.6 ≤ d) :
    Gain p z (c*0.16670) :=
  rate h hc (by norm_num : (0.6:ℝ) ≤ 1) hd rawLong60

lemma long50 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.5 ≤ d) :
    Gain p z (c*0.146) :=
  rate h hc (by norm_num : (0.5:ℝ) ≤ 1) hd rawLong50

lemma long40 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.4 ≤ d) :
    Gain p z (c*0.118) :=
  rate h hc (by norm_num : (0.4:ℝ) ≤ 1) hd rawLong40

lemma long25 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.25 ≤ d) :
    Gain p z (c*0.074) :=
  rate h hc (by norm_num : (0.25:ℝ) ≤ 1) hd rawLong25

private lemma at_zero {u v : ℝ} {m : CadencePN} {F : Fontaine p} {y : ℂ_[p]}
    (hu : 0 < u) (hv : 0 < v) (h : m.test F y 0 g) :
    Segment (m.test F y) 0 u v (linearRead g 0 0) := by
  apply segment_read le_rfl hu hv
  intro x h₁ h₂
  rw [zero_mul] at h₁ h₂
  rw [le_antisymm h₂ h₁]
  simpa using h

set_option maxHeartbeats 2500000 in
lemma dyadic (hp : p.val=2) (h : Chart (p:=p) z s c d) (hc : 1 ≤ c) (hd : d ≤ 0) :
    Gain p z (42/107*d + 65/428) := by
  obtain ⟨A,rfl,hn,hj⟩ := h.change hc le_rfl
  refine ⟨0,A,le_rfl,hn,hj.val.mono (by norm_num),fun F => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv F (deriv_val F hj) (1)
  have hs := hj.val.coe
  have b₀ : (1+d)/2 ≤ risePay 2 0 (1) δ := by
    norm_num [risePay, previousPN, min_def, max_def]
    all_goals split_ifs <;> linarith
  have b₂ : d+1/2 ≤ joint (1/2) 0 (1) δ := by
    simp only [joint,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have b₃ : d ≤ min 0 δ := le_min (by linarith) hl
  refine ⟨⟨?_⟩,?_⟩
  · refine coverPlanQB2 hp
      (at_zero (by norm_num) (by norm_num)
        (risePN hs ht le_rfl (by norm_num) (g:=(1+d)/2) (by simpa [hp] using b₀)))
      (at_zero (by norm_num) (by norm_num)
        (twinPN hs (by norm_num) (by norm_num) (g:=(1)/2) (by simp [hp])))
      (at_zero (by norm_num) (by norm_num)
        (pair_singlePN hs ht le_rfl (by norm_num) (g:=d+1/2) (by simpa [hp] using b₂)))
      (at_zero (by norm_num) (by norm_num)
        (single_pairPN hs ht le_rfl (by norm_num) (g:=d) b₃)) ?_
    rw [Energy.R_valQB,amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num)]
    norm_num
    <;> linarith
  · intro r _ hr _
    have hb : (1:ℝ)/5 ≤ scalarQB .D p := by
      norm_num [scalarQB,Energy.overlapQB,hp,Energy.intersection,Energy.LQB,Energy.MQB,Energy.HQB]
    rw [Energy.R_valQB]
    constructor <;> linarith

set_option maxHeartbeats 2500000 in
lemma dyadicLow (hp : p.val=2) (h : Chart (p:=p) z s c d) (hc : 1/2 ≤ c) (hd : d ≤ -1/2) :
    Gain p z (42/107*d + 0.14) := by
  obtain ⟨A,rfl,hn,hj⟩ := h.change hc le_rfl
  refine ⟨0,A,le_rfl,hn,hj.val.mono (by norm_num),fun F => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv F (deriv_val F hj) (1/2)
  have hs := hj.val.coe
  have b₀ : (1+d)/2 ≤ risePay 2 0 (1/2) δ := by
    norm_num [risePay, previousPN, min_def, max_def]
    all_goals split_ifs <;> linarith
  have b₂ : d+1/2 ≤ joint (1/2) 0 (1/2) δ := by
    simp only [joint,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have b₃ : d ≤ min 0 δ := le_min (by linarith) hl
  refine ⟨⟨?_⟩,?_⟩
  · refine coverPlanQB2 hp
      (at_zero (by norm_num) (by norm_num)
        (risePN hs ht le_rfl (by norm_num) (g:=(1+d)/2) (by simpa [hp] using b₀)))
      (at_zero (by norm_num) (by norm_num)
        (twinPN hs (by norm_num) (by norm_num) (g:=(1/2)/2) (by simp [hp])))
      (at_zero (by norm_num) (by norm_num)
        (pair_singlePN hs ht le_rfl (by norm_num) (g:=d+1/2) (by simpa [hp] using b₂)))
      (at_zero (by norm_num) (by norm_num)
        (single_pairPN hs ht le_rfl (by norm_num) (g:=d) b₃)) ?_
    rw [Energy.R_valQB,amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num)]
    norm_num
    <;> linarith
  · intro r _ hr _
    have hb : (1:ℝ)/5 ≤ scalarQB .D p := by
      norm_num [scalarQB,Energy.overlapQB,hp,Energy.intersection,Energy.LQB,Energy.MQB,Energy.HQB]
    rw [Energy.R_valQB]
    constructor <;> linarith

end CubesFive.Q2

namespace CubesFive.Q4
open Real MeasureTheory OrderTriple OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open Neighbours (linearRead amount_read segment_read)
open SquareProfile (cost row Chart)
open scoped Classical Matrix BigOperators

def Gain (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ (w : ℝ) (A : Flag), 0 ≤ w ∧ A.pivot (row t) ≠ 0 ∧
    VBound p.val (A.slope (row t)) 0 ∧
    ∀ F : Jets.Fontaine p, Column.PayFB F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p]) .D w
      (Energy.RFB .D * g + Shape.square.penalty A*w)

def Net (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) :=
  Gain p t (g + |padVal t|/2)

def Earnings {ι : Type} [Fintype ι] (p : Nat.Primes) (t : ι → PadicAlgCl p.val) (g : ℝ) :=
  ∃ d : ι → ℝ, (∀ i, Net p (t i) (d i)) ∧ g ≤ ∑ i, d i

variable {p : Nat.Primes} {z : PadicAlgCl p.val} {s c d g g' : ℝ}

lemma Gain.mono (h : Gain p z g) (le : g' ≤ g) : Gain p z g' := by
  obtain ⟨w,A,hw,hp,hv,h⟩ := h
  refine ⟨w,A,hw,hp,hv,fun F => ?_⟩
  have he := add_le_add_left (mul_le_mul_of_nonneg_left le (Energy.mass_posFB .D).le)
    (Shape.square.penalty A*w)
  exact ⟨(h F).plan.map fun P => P.restrict he, fun x hx hc hw =>
    ⟨he.trans ((h F).upper x hx hc hw).1,he.trans ((h F).upper x hx hc hw).2⟩⟩

lemma Net.mono (h : Net p z g) (le : g' ≤ g) : Net p z g' :=
  Gain.mono h (add_le_add_left le _)

lemma Gain.net (h : Gain p z g) (hv : VExact p.val z 0) : Net p z g := by
  rw [Net,show padVal z = 0 from hv.log_eq,abs_zero,zero_div,add_zero]
  exact h

lemma Gain.adjust (h : Gain p z g) (hv : VExact p.val z c) : Net p z (g-|c|/2) := by
  rw [Net,show padVal z = c from hv.log_eq,sub_add_cancel]
  exact h

theorem income_eq (s w c d : ℝ) (hd : d ≤ c) :
    income s w c d = amount 1 (45/35) (one w c) + amount (45/35) (90/35) (two w c d)
      + amount (90/35) 3 (one w c) - s*w := by
  have hv (a b : ℝ) : amount a b (two w c d) =
      cut a b w d + cut a b w (2*c-d) - (log b-log a)*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log a) (log b) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show (log b-log a) * w = ∫ _t in log a..log b, w by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu (a b : ℝ) : amount a b (one w c) = cut a b w c - (log b - log a)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log b - log a)*(w/2) = ∫ _t in log a..log b, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  rw [hv,hu,hu,income,log_one]
  ring

lemma income_scale (s w c d x : ℝ) (hx : 0 ≤ x) :
    income s (x*w) (x*c) (x*d) = x*income s w c d := by
  unfold income
  rw [show 2*(x*c)-x*d=x*(2*c-d) by ring,cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx,
    cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx]
  ring

lemma rate {a b : ℝ} (h : Chart (p:=p) z s c d) (hc : 0 ≤ c)
    (ha : a ≤ 1) (hd : c*a ≤ d)
    (hg : ∃ w : ℝ, 0 ≤ w ∧ 19/18*b ≤ income s w 1 a) : Gain p z (c*b) := by
  obtain ⟨A,rfl,hp,hj⟩ := h.change le_rfl hd
  obtain ⟨w,hw,he⟩ := hg
  have hcw := mul_nonneg hc hw
  refine ⟨c*w,A,hcw,hp,hj.val.mono hc,fun F => .iso (one_seg F hj.val.coe _ _ _)
    (two_seg F hj.val.coe (deriv_val F hj) hc hcw _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  have h := mul_le_mul_of_nonneg_left he hc
  rw [← income_scale _ _ _ _ _ hc,mul_one,income_eq _ _ _ _ (mul_le_of_le_one_right hc ha)] at h
  rw [Energy.R_valFB]
  linarith only [h]

lemma loss (h : Chart (p:=p) z s c d) (hc : 0 ≤ c) (hd : d ≤ 0) :
    Gain p z (7/19*d) := by
  obtain ⟨A,rfl,hp,hj⟩ := h.change hc (show -(-d) ≤ d by linarith)
  refine ⟨0,A,le_rfl,hp,hj.val,fun F => .iso (one_seg F hj.val.coe _ _ _)
    (two_seg F hj.val.coe (deriv_val F hj) le_rfl le_rfl _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  rw [Energy.R_valFB,amount,amount,amount]
  rw [zero_two (by norm_num) (by norm_num) (neg_nonneg.mpr hd)]
  norm_num [one] <;> linarith

lemma short80 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.8 ≤ d) :
    Gain p z (c*0.36188) :=
  rate h hc (by norm_num : (0.8:ℝ) ≤ 1) hd rawShort80

lemma short75 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.75 ≤ d) :
    Gain p z (c*0.349) :=
  rate h hc (by norm_num : (0.75:ℝ) ≤ 1) hd rawShort75

lemma short70 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.7 ≤ d) :
    Gain p z (c*0.334) :=
  rate h hc (by norm_num : (0.7:ℝ) ≤ 1) hd rawShort70

lemma short60 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.6 ≤ d) :
    Gain p z (c*0.299) :=
  rate h hc (by norm_num : (0.6:ℝ) ≤ 1) hd rawShort60

lemma short50 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.5 ≤ d) :
    Gain p z (c*0.264) :=
  rate h hc (by norm_num : (0.5:ℝ) ≤ 1) hd rawShort50

lemma short25 (h : Chart (p:=p) z 0 c d) (hc : 0 ≤ c) (hd : c*0.25 ≤ d) :
    Gain p z (c*0.176) :=
  rate h hc (by norm_num : (0.25:ℝ) ≤ 1) hd rawShort25

lemma long80 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.8 ≤ d) :
    Gain p z (c*0.19545) :=
  rate h hc (by norm_num : (0.8:ℝ) ≤ 1) hd rawLong80

lemma long70 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.7 ≤ d) :
    Gain p z (c*0.177) :=
  rate h hc (by norm_num : (0.7:ℝ) ≤ 1) hd rawLong70

lemma long60 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.6 ≤ d) :
    Gain p z (c*0.158) :=
  rate h hc (by norm_num : (0.6:ℝ) ≤ 1) hd rawLong60

lemma long50 (h : Chart (p:=p) z (log 2/2) c d) (hc : 0 ≤ c) (hd : c*0.5 ≤ d) :
    Gain p z (c*0.134) :=
  rate h hc (by norm_num : (0.5:ℝ) ≤ 1) hd rawLong50

private lemma at_zero {u v : ℝ} {m : CadencePN} {F : Fontaine p} {y : ℂ_[p]}
    (hu : 0 < u) (hv : 0 < v) (h : m.test F y 0 g) :
    Segment (m.test F y) 0 u v (linearRead g 0 0) := by
  apply segment_read le_rfl hu hv
  intro x h₁ h₂
  rw [zero_mul] at h₁ h₂
  rw [le_antisymm h₂ h₁]
  simpa using h

set_option maxHeartbeats 2500000 in
lemma dyadic (hp : p.val=2) (h : Chart (p:=p) z s c d) (hc : 1/4 ≤ c) (hd : d ≤ -1) :
    Gain p z (7/19*d + 3/19) := by
  obtain ⟨A,rfl,hn,hj⟩ := h.change hc le_rfl
  refine ⟨0,A,le_rfl,hn,hj.val.mono (by norm_num),fun F => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv F (deriv_val F hj) (1/4)
  have hs := hj.val.coe
  have b₀ : (1+d)/2 ≤ risePay 2 0 (1/4) δ := by
    norm_num [risePay, previousPN, min_def, max_def]
    all_goals split_ifs <;> linarith
  have b₂ : d+1/2 ≤ joint (1/2) 0 (1/4) δ := by
    simp only [joint,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have b₃ : d ≤ min 0 δ := le_min (by linarith) hl
  refine ⟨⟨?_⟩,?_⟩
  · refine coverPlanFB2 hp
      (at_zero (by norm_num) (by norm_num)
        (risePN hs ht le_rfl (by norm_num) (g:=(1+d)/2) (by simpa [hp] using b₀)))
      (at_zero (by norm_num) (by norm_num)
        (pair_singlePN hs ht le_rfl (by norm_num) (g:=d+1/2) (by simpa [hp] using b₂)))
      (at_zero (by norm_num) (by norm_num)
        (single_pairPN hs ht le_rfl (by norm_num) (g:=d) b₃)) ?_
    rw [Energy.R_valFB,amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num), amount_read _ _ _ (by norm_num) (by norm_num)]
    norm_num
    <;> linarith
  · intro r _ hr _
    have hb : (1:ℝ)/5 ≤ scalarFB .D p := by
      norm_num [scalarFB,Energy.overlapFB,hp,Energy.intersection,Energy.LFB,Energy.MFB,Energy.HFB]
    rw [Energy.R_valFB]
    constructor <;> linarith

end CubesFive.Q4
end
