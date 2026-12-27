import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup046

-- SPDX-License-Identifier: Apache-2.0

section
-- Duet
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project
open Seven (fiberFourier fiber_fourier_parseval)
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {n H Q B k : ℕ} [Fintype (Γ n)] {c z : O} {ρ θ : Freq}
  {ξ η : AddChar G ℂ} {F D : G → ℂ} {δ M : ℝ}

def duet (A F D : G → ℂ) := ∑ x, star (F x) * (D x * A x)

lemma duet_eq (A F D : G → ℂ) :
    duet A F D = 𝔼 ξ, 𝔼 η,
      star (fiberFourier F ξ) * (fiberFourier D η * fiberFourier A (ξ-η)) := by
  rw [duet,WedgeGrid.paired_parseval]
  simp only [Aux.product_transform,mul_expect]

abbrev Dual (G : Type) [AddCommGroup G] := AddChar G ℂ

def bill (K : Dual G → Dual G → ℝ) (F D : G → ℂ) :=
  𝔼 ξ, ∑ η, ‖fiberFourier F ξ‖ * (‖fiberFourier D η‖ * K ξ η)

lemma duet_bill {A F D : G → ℂ} {K : Dual G → Dual G → ℝ}
    (h : ∀ ξ η, ‖fiberFourier A (ξ-η)‖ ≤ Fintype.card G * K ξ η) :
    ‖duet A F D‖ ≤ bill K F D := by
  rw [duet_eq,bill]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect fun ξ _ => ?_)
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  have he : (𝔼 η, Fintype.card G * (‖fiberFourier F ξ‖ * (‖fiberFourier D η‖ * K ξ η))) =
       ∑ η, ‖fiberFourier F ξ‖ * (‖fiberFourier D η‖ * K ξ η) := by
    rw [← mul_expect,Fintype.expect_eq_sum_div_card,AddChar.card_eq]
    field_simp
  refine le_trans ?_ he.le
  refine expect_le_expect fun η _ => ?_
  rw [norm_mul,norm_star,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h ξ η) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  ring

lemma duet_inner {F D : Γ n → ℂ} (hρ : ∀ x, ‖ρ x‖ = 1) (c : O) (hb : 0 < B)
    (hf : ∀ x, F x ≠ 0 → Inner n B k x) :
    duet (phase ρ c) F D = duet (blur (gridMap n) B k ρ (phase ρ c)) F D := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : F x = 0
  · simp [hx]
  rw [blur_inner hρ c hb (hf x hx)]

end
end Sixteen.Front.High

end

section
-- Synth
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

def Rational (L : ℝ) (ρ : Freq) :=
  ∃ p : Ideal O, p ≠ 0 ∧ p.absNorm ≤ exp L ∧ Period p ρ

lemma Rational.mul (h : Rational L ρ) (h' : Rational M θ) : Rational (L+M) (ρ * θ) := by
  obtain ⟨p,hp,hl,hρ⟩ := h
  obtain ⟨q,hq,hm,hθ⟩ := h'
  refine ⟨p*q,mul_ne_zero hp hq,?_,?_⟩
  · rw [map_mul,Nat.cast_mul,exp_add]
    exact mul_le_mul hl hm (Nat.cast_nonneg _) (exp_pos _).le
  intro x y hx
  rw [mul_apply,mul_apply,hρ.mono Ideal.mul_le_left x y hx,hθ.mono Ideal.mul_le_right x y hx]

lemma Rational.mono (h : Rational L ρ) (hl : L ≤ M) : Rational M ρ := by
  obtain ⟨p,hp,hp',hρ⟩ := h
  exact ⟨p,hp,hp'.trans (exp_le_exp.mpr hl),hρ⟩

lemma Rational.finite (h : Rational L ρ) : FinitePhase ⌊exp L⌋₊ ρ := by
  obtain ⟨p,hp,hp',hρ⟩ := h
  exact ⟨p,hp,Nat.le_floor hp',hρ⟩

lemma rational_one (hl : 0 ≤ L) : Rational L 1 :=
  ⟨1,one_ne_zero,by simpa using Real.one_le_exp_iff.mpr hl,fun _ _ _ => by simp⟩

def Synth (L C : ℝ) (f : O → ℝ) : Prop :=
  0 ≤ C ∧ ∀ {I : Type} [Fintype I] (y : I → O) (w : I → ℂ) (R : ℝ), 0 ≤ R →
    (∀ ρ, Rational L ρ → ‖∑ i, w i * ρ (y i)‖ ≤ R) →
    ‖∑ i, w i * (f (y i) : ℂ)‖ ≤ C * R

lemma Synth.mono (h : Synth L C f) (hl : L ≤ M) (hc : C ≤ D) : Synth M D f := by
  refine ⟨h.1.trans hc,?_⟩
  intro I hI y w R hr hρ
  exact (h.2 y w R hr fun ρ h => hρ ρ (h.mono hl)).trans (mul_le_mul_of_nonneg_right hc hr)

lemma Synth.one (hl : 0 ≤ L) : Synth L 1 (fun _ => 1) := by
  refine ⟨zero_le_one,?_⟩
  intro I hI y w R hr hρ
  simpa using hρ 1 (rational_one hl)

lemma Synth.mul (h : Synth L C f) (h' : Synth M D g) :
    Synth (L+M) (C*D) (fun x => f x * g x) := by
  refine ⟨mul_nonneg h.1 h'.1,?_⟩
  intro I hI y w R hr hρ
  have he (ρ : Freq) (hp : Rational L ρ) :
      ‖∑ i, (w i * (g (y i):ℂ)) * ρ (y i)‖ ≤ D*R := by
    have ht := h'.2 y (fun i => w i * ρ (y i)) R hr
      (fun θ hθ => by simpa only [mul_apply,mul_assoc] using hρ _ (hp.mul hθ))
    simpa only [mul_assoc,mul_left_comm,mul_comm] using ht
  simpa only [Complex.ofReal_mul,mul_assoc,mul_left_comm,mul_comm]
    using h.2 y (fun i => w i * (g (y i):ℂ)) (D*R) (mul_nonneg h'.1 hr) he

end
end Sixteen.Front.High

end

section
-- SynthOps
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

lemma Synth.add (h : Synth L C f) (h' : Synth L D g) :
    Synth L (C+D) (fun x => f x + g x) := by
  refine ⟨add_nonneg h.1 h'.1,?_⟩
  intro I hI y w R hr hρ
  simp only [Complex.ofReal_add,mul_add,sum_add_distrib,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 y w R hr hρ) (h'.2 y w R hr hρ))

lemma Synth.scale (h : Synth L C f) (c : ℝ) :
    Synth L (|c| * C) (fun x => c * f x) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1,?_⟩
  intro I hI y w R hr hρ
  have ht := mul_le_mul_of_nonneg_left (h.2 y w R hr hρ) (abs_nonneg c)
  simp only [Complex.ofReal_mul,mul_left_comm (w _) (c:ℂ),← mul_sum,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact ht

omit [Fintype I] in
lemma Synth.sum (s : Finset I) {f : I → O → ℝ} {c : I → ℝ}
    (h : ∀ i ∈ s, Synth L (c i) (f i)) :
    Synth L (∑ i ∈ s, c i) (fun x => ∑ i ∈ s, f i x) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).1,?_⟩
  intro J hJ y w R hr hρ
  simp only [Complex.ofReal_sum,mul_sum,sum_mul]
  rw [sum_comm]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).2 y w R hr hρ)

omit [Fintype I] in
lemma Synth.prod (s : Finset I) {f : I → O → ℝ} {c l : I → ℝ}
    (h : ∀ i ∈ s, Synth (l i) (c i) (f i)) :
    Synth (∑ i ∈ s, l i) (∏ i ∈ s, c i) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Synth.one (le_refl 0))
  | insert a s ha ih =>
    simpa [ha] using (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Synth.pow (h : Synth L C f) (k : ℕ) :
    Synth (k*L) (C^k) (fun x => (f x)^k) := by
  induction k with
  | zero => simpa using Synth.one (le_refl 0)
  | succ k ih => simpa [pow_succ,add_mul] using ih.mul h

end
end Sixteen.Front.High

end

section
-- Pulse
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

def pulse (P : Ideal O) (x : O) : ℝ := if x ∈ P then 1 else 0
def hits (A : Row) (x : O) := ∑ p ∈ A, pulse p x

lemma hits_card (A : Row) (x : O) : hits A x = (divisors A x).card := by
  simp only [hits,pulse,divisors,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma pulse_cost {P : Ideal O} (hp : P ≠ 0) (hl : P.absNorm ≤ exp L) :
    Synth L 1 (pulse P) := by
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos hp).ne'
  let _ := Fintype.ofFinite (O ⧸ P)
  let q := (Ideal.Quotient.mk P).toAddMonoidHom
  have he (x : O) : (pulse P x:ℂ) = 𝔼 ξ : AddChar (O ⧸ P) ℂ, ξ (q x) := by
    rw [AddChar.expect_apply_eq_ite]
    simp [pulse,q,Ideal.Quotient.eq_zero_iff_mem]; split <;> simp
  refine ⟨zero_le_one,?_⟩
  intro I hI y w R hr hρ
  simp only [he,mul_expect,one_mul]
  rw [← expect_sum_comm]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun ξ _ => ?_)
  refine hρ (ξ.compAddMonoidHom q) ⟨P,hp,hl,?_⟩
  intro x y hxy
  exact congrArg ξ (Ideal.Quotient.eq.mpr hxy)

lemma hits_cost (hp : ∀ p ∈ A, Prime p) (hm : ∀ p ∈ A, p.absNorm ≤ exp M) :
    Synth M A.card (hits A) := by
  have he := Synth.sum A (c:=fun _ => 1) (fun p h => pulse_cost (hp p h).ne_zero (hm p h))
  unfold hits
  simpa using he

lemma hits_nonneg (A : Row) (x : O) : 0 ≤ hits A x := by
  rw [hits_card]; positivity

lemma hits_limit (hp : ∀ p ∈ A, Prime p) (hm : ∀ p ∈ A, exp M ≤ p.absNorm)
    (hx : x ≠ 0) (hy : nrm x ≤ exp Y) :
    hits A x * M ≤ Y := by
  have hd := divides_norm (A:=divisors A x) (fun _ h => hp _ (mem_filter.mp h).1)
    (v:=x) (fun _ h => (mem_filter.mp h).2)
  have he : normD (divisors A x) ≤ nrm x := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hx)) hd
  rw [hits_card,← exp_le_exp,exp_nat_mul,← prod_const]
  refine le_trans ?_ ((Nat.cast_le.mpr he).trans hy)
  rw [normD,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p h => hm p (mem_filter.mp h).1

end
end Sixteen.Front.High

end

section
-- PulseCost
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

def Census (C : ℝ) :=
  ∀ M : ℝ, 1 ≤ M → ∀ A : Row, (∀ p ∈ A, Prime p) →
    (∀ p ∈ A, p.absNorm ≤ exp M) → 1 + (A.card:ℝ) ≤ exp (C*M)

lemma census_bound (hr : RangeInfo A L) (hl : 0 ≤ M)
    (hm : ∀ p ∈ A, p.absNorm ≤ exp M) :
    1+(A.card:ℝ) ≤ exp (M+2*L) := by
  have hd : (A.card : ℝ) ≤ exp M * ∑ p ∈ A, prob p := by
    rw [mul_sum]
    conv_lhs => rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [prob,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (absNorm_pos (hr.prime p hp).ne_zero))).mpr
      (by simpa using hm p hp)
  have hl' : 0 < L := by linarith only [hr.two]
  have hh : ∑ p ∈ A, prob p ≤ 2 * L :=
    hr.reciprocal.trans (mul_le_mul_of_nonneg_left (log_le_self hl'.le) (by norm_num))
  rw [exp_add]
  have ha := hd.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  have hb := add_le_add (one_le_exp_iff.mpr hl) ha
  exact hb.trans (by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (2*L)) (exp_pos M).le])

lemma census : ∃ C, 1 ≤ C ∧ Census C := by
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.1 selScale_eventually
  let R := max 1 Y
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨1+2*R,by linarith,?_⟩
  intro M hM A hp hm
  have hm' : 0 ≤ M := by linarith
  have h₁ : R ≤ R*M := le_mul_of_one_le_right (by linarith) hM
  have h₂ : M ≤ R*M := le_mul_of_one_le_left hm' hR
  rw [add_mul,one_mul,mul_assoc]
  exact census_bound ⟨hp,fun p h => (hm p h).trans (exp_le_exp.mpr h₂),
    hY (R*M) ((le_max_right _ _).trans h₁)⟩ hm' hm

lemma one_hits (hc : Census C) (hm : 1 ≤ M) (hp : ∀ p ∈ A, Prime p)
    (hh : ∀ p ∈ A, p.absNorm ≤ exp M) (hN : 1 ≤ N) :
    Synth M (exp (C*M)) (fun x => 1 - hits A x/N) := by
  have hn : 0 < N := by linarith
  have h := (Synth.one (zero_le_one.trans hm)).add ((hits_cost hp hh).scale (-(1/N)))
  have he : |-(1/N)| * (A.card:ℝ) ≤ A.card := by
    rw [abs_neg,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (one_div_le_one_div_of_le zero_lt_one hN |>.trans_eq one_div_one)
  simpa only [sub_eq_add_neg,div_eq_mul_inv,one_mul,mul_one,neg_mul,mul_comm] using
    h.mono le_rfl ((add_le_add_right he (1:ℝ)).trans (hc _ hm A hp hh))

end
end Sixteen.Front.High

end

section
-- RootProduct
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

def rootProduct (k : ℕ) (u : ℝ) := ∏ j ∈ range k, (1 - u/(j+1))

lemma root_zero (k : ℕ) : rootProduct k 0 = 1 := by simp [rootProduct]

lemma root_integer {h : ℕ} (hh : 0 < h) (he : h ≤ k) : rootProduct k h = 0 := by
  refine prod_eq_zero (mem_range.mpr (show h-1 < k by omega)) ?_
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel hh,div_self (by positivity)]
  simp

lemma root_abs {h : ℕ} (hh : 0 < h) (k : ℕ) :
    |rootProduct k h| ≤ (h.choose k:ℝ) := by
  induction k with
  | zero => simp [rootProduct]
  | succ k ih =>
    rcases le_or_gt h (k+1) with he|he
    · rw [root_integer hh he,abs_zero]; positivity
    have hk : (0:ℝ) < k+1 := by positivity
    have hp : (k:ℝ)+1 < h := by exact_mod_cast he
    have hx : 1 - (h:ℝ)/(k+1) ≤ 0 := sub_nonpos.mpr
      ((one_le_div hk).mpr hp.le)
    rw [rootProduct,prod_range_succ,abs_mul,abs_of_nonpos hx]
    refine (mul_le_mul_of_nonneg_right ih (neg_nonneg.mpr hx)).trans ?_
    have hd := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq h k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show k ≤ h by omega)] at hd
    push_cast at hd
    apply (mul_le_mul_iff_left₀ hk).mp
    rw [hd]
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) (h.choose k)]

lemma root_cost (hc : Census C) (hm : 1 ≤ M) (hp : ∀ p ∈ A, Prime p)
    (hh : ∀ p ∈ A, p.absNorm ≤ exp M) (k : ℕ) :
    Synth (k*M) (exp (C*(k*M))) (fun x => rootProduct k (hits A x)) := by
  have he := Synth.prod (range k) (c:=fun _ => exp (C*M)) (l:=fun _ => M)
    (f:=fun j x => 1 - hits A x/(j+1)) (fun j _ =>
      one_hits hc hm hp hh (by simp : 1 ≤ (j:ℝ)+1))
  simpa only [rootProduct,prod_const,sum_const,nsmul_eq_mul,card_range,← exp_nat_mul,
    mul_left_comm C (k:ℝ)] using he

end
end Sixteen.Front.High

end

section
-- RootPrice
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

lemma choose_price (h k : ℕ) (hr : 0 < R) :
    (h.choose k:ℝ) ≤ R^k * exp (h / R) := by
  rcases le_or_gt k h with hk|hk
  · have hu : (1/R)^k * (h.choose k:ℝ) ≤ (1/R+1)^h := by
      rw [add_pow]
      simp only [one_pow,mul_one]
      exact single_le_sum (s:=range (h+1)) (f:=fun i => (1/R)^i * (h.choose i:ℝ)) (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    have hh : (1/R+1)^h ≤ exp (h/R) := by
      rw [div_eq_mul_one_div (a:=(h:ℝ)),exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    have he := hu.trans hh
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < R^k)] at he
    exact he
  rw [Nat.choose_eq_zero_of_lt hk,Nat.cast_zero]
  positivity

lemma root_price (h k : ℕ) (hr : 1 ≤ R) :
    |rootProduct k h| ≤ R^k * exp (h / R) := by
  rcases h.eq_zero_or_pos with he|he
  · simpa [he,root_zero] using one_le_pow₀ (n:=k) hr
  exact (root_abs he k).trans (choose_price h k (zero_lt_one.trans_le hr))

lemma avoid_hit {A : Row} (hx : 0 < (divisors A x).card) :
    Project.avoid A x = 0 := by
  obtain ⟨p,hp⟩ := card_pos.mp hx
  obtain ⟨ha,hy⟩ := mem_filter.mp hp
  exact prod_eq_zero ha (by simp [hy])

lemma avoid_nohit {A : Row} (hx : (divisors A x).card = 0) :
    Project.avoid A x = 1 := by
  refine prod_eq_one fun p hp => ?_
  have hh : x ∉ p := fun h => (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩⟩).ne' hx
  simp [hh]

end
end Sixteen.Front.High

end

section
-- Shade
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

def Shade (Y R C L : ℝ) (A : Row) :=
  ∃ f, Synth L (exp (C*L)) f ∧
    ∀ x : O, x ≠ 0 → nrm x ≤ exp Y →
      f x ∈ Set.Icc (0:ℝ) (exp (-hits A x / R)) ∧ (hits A x = 0 → f x = 1)

lemma Shade.mono (h : Shade Y R C L A) (hc : 0 ≤ C) (hl : L ≤ M) :
    Shade Y R C M A := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨f,hf.mono hl (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hc)),hh⟩

lemma Shade.union (h : Shade Y R C L A) (hg : Shade Y R C M J)
    (ha : Disjoint A J) : Shade Y R C (L+M) (A ∪ J) := by
  obtain ⟨f,hf,h₁⟩ := h
  obtain ⟨g,hg,h₂⟩ := hg
  refine ⟨_,by rw [mul_add,exp_add]; exact hf.mul hg,?_⟩
  intro x hx hy
  obtain ⟨⟨hf₁,hf₂⟩,hf₃⟩ := h₁ x hx hy
  obtain ⟨⟨hg₁,hg₂⟩,hg₃⟩ := h₂ x hx hy
  have he : hits (A∪J) x = hits A x + hits J x := sum_union ha
  rw [he,neg_add,add_div,exp_add]
  refine ⟨⟨mul_nonneg hf₁ hg₁,mul_le_mul hf₂ hg₂ hg₁ (exp_pos _).le⟩,?_⟩
  intro h₀
  rw [hf₃ (by linarith [hits_nonneg A x,hits_nonneg J x]),
      hg₃ (by linarith [hits_nonneg A x,hits_nonneg J x]),one_mul]

lemma shade_bound (hR : 0 < R) (hN : 1 ≤ N) {v : ℝ} (h : 0 ≤ v) (he : v ≤ N)
    (hm : N/R ≤ k) : (1-v/N)^k ∈ Set.Icc (0:ℝ) (exp (-v/R)) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have h₀ := sub_nonneg.mpr ((div_le_one hn).mpr he)
  refine ⟨pow_nonneg h₀ _,?_⟩
  have h₁ : 1-v/N ≤ exp (-v/N) := by
    rw [neg_div,sub_eq_add_neg,add_comm]; exact add_one_le_exp _
  refine (pow_le_pow_left₀ h₀ h₁ k).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have ha := mul_le_mul_of_nonpos_right hm (show -v/N ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hn.le)
  exact ha.trans_eq (by field_simp)

end
end Sixteen.Front.High

end

section
-- ShadeBlock
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

lemma shade_block (hc : Census C) (hC : 0 ≤ C) (hr : 0 < R) (hm : 1 ≤ M) (hy : M ≤ Y)
    (hp : ∀ p ∈ A, Prime p) (hu : ∀ p ∈ A, p.absNorm ≤ exp M)
    (hl : ∀ p ∈ A, exp (M/2) ≤ p.absNorm) :
    Shade Y R C (2*Y/R + M) A := by
  let N := 2*Y/M
  let m := ⌈N/R⌉₊
  have hM : 0 < M := zero_lt_one.trans_le hm
  have hn : 1 ≤ N := (one_le_div hM).mpr (by linarith)
  have h₀ : 0 ≤ N := zero_le_one.trans hn
  have hc' := (one_hits hc hm hp hu hn).pow m
  have hm' : (m:ℝ)*M ≤ 2*Y/R + M := by
    have hf : (m:ℝ) ≤ N/R+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ N/R)).le
    refine (mul_le_mul_of_nonneg_right hf hM.le).trans_eq ?_
    unfold N
    field_simp
  refine Shade.mono (L:=(m:ℝ)*M) ?_ hC hm'
  refine ⟨fun x => (1-hits A x/N)^m,?_,?_⟩
  · rw [← mul_assoc,mul_comm C (m:ℝ),mul_assoc,exp_nat_mul]
    exact hc'
  intro x hx hx'
  have hv : hits A x ≤ N := (le_div_iff₀ hM).mpr
    (by linarith only [hits_limit hp hl hx hx'])
  exact ⟨shade_bound hr hn (hits_nonneg _ _) hv (Nat.le_ceil _),fun h => by simp [h]⟩

def shadeFee (Y R : ℝ) (n : ℕ) := ((n:ℝ)+1)*(2*Y/R+2^n)

lemma shade_all (hc : Census C) (hC : 0 ≤ C) (hr : 0 < R)
    (n : ℕ) (hy : 2^n ≤ Y) (hp : ∀ p ∈ A, Prime p) (hu : ∀ p ∈ A, p.absNorm ≤ exp (2^n)) :
    Shade Y R C (shadeFee Y R n) A := by
  induction n generalizing A with
  | zero =>
    rw [shadeFee,Nat.cast_zero,zero_add,one_mul]
    refine shade_block hc hC hr (by simp) hy hp hu ?_
    intro p h
    have hh : exp ((2:ℝ)^0/2) ≤ 2 :=
      (le_log_iff_exp_le (by norm_num)).mp (by norm_num; linarith only [Real.log_two_gt_d9])
    exact hh.trans (by exact_mod_cast two_le_absNorm_of_prime (hp p h))
  | succ n ih =>
    let d := A.filter fun p => p.absNorm ≤ exp (2^n)
    have hd : d ⊆ A := filter_subset _ _
    have h₂ : (2:ℝ)^n ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have he := ih (A:=d) (h₂.trans hy) (fun p h => hp p (hd h)) (fun p h => (mem_filter.mp h).2)
    have hf : Shade Y R C (2*Y/R + 2^(n+1)) (A \ d) := by
      refine shade_block hc hC hr (one_le_pow₀ (by norm_num)) hy
        (fun p h => hp p (mem_sdiff.mp h).1) (fun p h => hu p (mem_sdiff.mp h).1) ?_
      intro p h
      obtain ⟨h₁,h₃⟩ := mem_sdiff.mp h
      rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num)]
      exact le_of_not_ge (fun hn => h₃ (mem_filter.mpr ⟨h₁,hn⟩))
    have hh := he.union hf disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hd] at hh
    refine hh.mono hC ?_
    unfold shadeFee
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (n:ℝ)+1)]

end
end Sixteen.Front.High

end

section
-- SmallApprox
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}

def fee (Y R : ℝ) (n k : ℕ) := shadeFee Y R n + k*(2:ℝ)^n

structure Screens (A : Row) (Y R C : ℝ) (n k : ℕ) (f : O → ℝ) : Prop where
  synth : Synth (fee Y R n k) (exp (C*fee Y R n k)) f
  max : ∀ x : O, x ≠ 0 → nrm x ≤ exp Y → |f x| ≤ R^k
  error : ∀ x : O, x ≠ 0 → nrm x ≤ exp Y →
    |Project.avoid A x - f x| ≤ ((divisors A x).card.choose k:ℝ)

theorem screens (hc : Census C) (hC : 0 ≤ C) (hr : 1 ≤ R)
    (n k : ℕ) (hy : 2^n ≤ Y) (hp : ∀ p ∈ A, Prime p) (hu : ∀ p ∈ A, p.absNorm ≤ exp (2^n)) :
    ∃ f, Screens A Y R C n k f := by
  have hR := zero_lt_one.trans_le hr
  obtain ⟨f,hf,he⟩ := shade_all hc hC hR n hy hp hu
  have hg := root_cost hc (one_le_pow₀ (by norm_num)) hp hu k
  refine ⟨fun x => f x * rootProduct k (hits A x),?_,?_,?_⟩
  · rw [fee,mul_add,exp_add]
    exact hf.mul hg
  · intro x hx h
    obtain ⟨⟨h₁,h₂⟩,_⟩ := he x hx h
    rw [abs_mul,abs_of_nonneg h₁,hits_card]
    rw [hits_card] at h₂
    refine (mul_le_mul h₂ (root_price _ _ hr) (abs_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [neg_div,exp_neg]
    field_simp
  intro x hx h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he x hx h
  rcases (divisors A x).card.eq_zero_or_pos with h₀|h₀
  · have hz : hits A x = 0 := by simp [hits_card,h₀]
    rw [avoid_nohit h₀,h₃ hz,hz,root_zero,mul_one,sub_self,abs_zero]
    exact Nat.cast_nonneg _
  rw [avoid_hit h₀,zero_sub,abs_neg,abs_mul,abs_of_nonneg h₁,hits_card]
  have h₄ := h₂.trans (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hits_nonneg _ _)) hR.le))
  exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans (root_abs h₀ k)

end
end Sixteen.Front.High

end

section
-- ChooseHits
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}
variable {n H T m : ℕ} [Fintype (Γ n)] {c : O}

lemma choose_hits (A : Row) (k : ℕ) (x : O) :
    (((divisors A x).card.choose k):ℝ) =
      ∑ d ∈ A.powersetCard k, if ∀ p ∈ d, x ∈ p then (1:ℝ) else 0 := by
  have he : (A.powersetCard k).filter (fun d => ∀ p ∈ d, x ∈ p) =
      (divisors A x).powersetCard k := by
    ext d
    simp only [mem_filter,mem_powersetCard,subset_iff,divisors]
    grind
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]

lemma choose_crt (hp : ∀ p ∈ d, Prime p) (hH : geoConst K * H ≤ T)
    (hT : 32*(T:ℝ) ≤ (n:ℝ)) (hd : normD d < H^8) (c : O) :
    (∑ v : Γ n, if ∀ p ∈ d, lift v+c ∈ p then (1:ℝ) else 0) ≤
      Fintype.card (Γ n) * (2*∏ p ∈ d, prob p) := by
  let y (p : Ideal O) := resMap p (-c)
  have hh := uniform_CRT n hp hH (by simpa using hT : 32*(T:ℝ) ≤ 1*(n:ℝ))
    zero_le_one le_rfl hd y
  have he (v : Γ n) : (∀ p ∈ d, readPlaces v p = y p) ↔ ∀ p ∈ d, lift v+c ∈ p := by
    refine forall₂_congr fun p hp' => ?_
    unfold y readPlaces
    rw [resMap_eq (hp p hp'),sub_neg_eq_add]
  have he' : (∏ p ∈ d, 1 / (Fintype.card (ResField p):ℝ)) = ∏ p ∈ d, prob p :=
    prod_congr rfl fun p h => by rw [resField_card (hp p h),prob]
  simp only [he,he',uniform,← Finset.mul_sum,one_mul] at hh
  have hn : 0 < (Fintype.card (Γ n):ℝ) := by positivity
  rw [mul_comm (Fintype.card (Γ n):ℝ),← div_le_iff₀ hn,← inv_mul_eq_div,← one_div]
  linarith only [(abs_le.mp hh).2]

lemma term_sum (hA : RangeInfo A L) (hR : 0 < R) (k : ℕ) :
    (∑ d ∈ A.powersetCard k, ∏ p ∈ d, prob p) ≤ exp (2*R*log L) / R^k := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  have he (d) (h : d ∈ A.powersetCard k) :
      (∏ p ∈ d, prob p)*R^k = ∏ p ∈ d, R*prob p := by
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp h).2,mul_comm]
  rw [sum_congr rfl he]
  have hs : A.powersetCard k ⊆ A.powerset :=
    fun d h => mem_powerset.mpr (mem_powersetCard.mp h).1
  refine (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ =>
    prod_nonneg fun p _ => mul_nonneg hR.le (prob_nn p))).trans ?_
  rw [← prod_add_one]
  refine le_trans (b:=exp (∑ p ∈ A, R * prob p)) ?_ ?_
  · rw [exp_sum]
    exact prod_le_prod₀ (fun p _ => add_nonneg (mul_nonneg hR.le (prob_nn _)) zero_le_one)
      (fun p _ => add_one_le_exp _)
  rw [← mul_sum,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left hA.reciprocal hR.le).trans_eq (by ring)

end
end Sixteen.Front.High

end

section
-- ScreenMean
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {I : Type} [Fintype I] {f g : O → ℝ} {A J d : Row}
  {B L M N C D R Y : ℝ} {ρ θ : Freq} {x : O} {k : ℕ}
variable {n H T m : ℕ} [Fintype (Γ n)] {c : O}

def defects (A : Row) (f : O → ℝ) (y : O) := |Project.avoid A y - f y|

theorem Screens.grid (hs : Screens A Y R C m k f) (hA : RangeInfo A L)
    (hH : geoConst K * H ≤ T) (hT : 32*(T:ℝ) ≤ (n:ℝ))
    (hd : ∀ d ∈ A.powersetCard k, normD d < H^8)
    (hx : ∀ v : Γ n, lift v + c ≠ 0 ∧ nrm (lift v+c) ≤ exp Y) (hD : 0 < D) :
    (∑ v : Γ n, defects A f (lift v+c)) ≤
      Fintype.card (Γ n) * (2 * (exp (2*D*log L)/D^k)) := by
  have h₁ := term_sum hA hD k
  have h₂ : (∑ v : Γ n, defects A f (lift v+c)) ≤
      ∑ v : Γ n, ∑ d ∈ A.powersetCard k, if ∀ p ∈ d, lift v+c ∈ p then (1:ℝ) else 0 :=
    sum_le_sum fun v _ => (hs.error _ (hx v).1 (hx v).2).trans_eq (choose_hits _ _ _)
  refine h₂.trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun d h =>
    choose_crt (fun p hp => hA.prime _ ((mem_powersetCard.mp h).1 hp)) hH hT (hd d h) _

lemma screen_norm (hu : ∀ p ∈ A, p.absNorm ≤ exp M)
    (hh : exp (k*M) < (H:ℝ)^8) (hd : d ∈ A.powersetCard k) : normD d < H^8 := by
  obtain ⟨ha,hk⟩ := mem_powersetCard.mp hd
  have he : (normD d:ℝ) ≤ exp (k*M) := by
    rw [← hk,exp_nat_mul,← prod_const,normD,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p h => hu p (ha h))
  exact_mod_cast he.trans_lt hh

def weighted (A : Row) (f g : O → ℝ) (x : O) := (Project.avoid A x - f x) * g x

lemma change_form {F D' : Γ n → ℂ} (hf : Bounded F C) (hd : Bounded D' C)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hg : ∀ v : Γ n, |g (lift v+c)| ≤ L)
    (he : ∑ v : Γ n, defects A f (lift v+c) ≤ Y) :
    ‖form (fun v => weighted A f g (lift v+c)) F D'‖ ≤ Y*(L*C^2) := by
  unfold form weighted
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (hf _) (mul_le_mul
    (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)) (hd _) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) hL)) (by positivity) hC).trans_eq ?_
  unfold defects
  ring

end
end Sixteen.Front.High

end

section
-- Tones
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}

abbrev Note (p : Ideal O) := AddChar (ResField p) ℂ
abbrev Tune (A : Row) := (p : A) → Note p.val

def tone (u : Tune A) : Freq :=
  ⟨fun x => ∏ p : A, u p (resMap p.val x), by simp,
    fun x y => by simp only [map_add,AddChar.map_add_eq_mul,prod_mul_distrib]⟩

def used (u : Tune A) := A.filter fun p => ∃ h : p ∈ A, u ⟨p,h⟩ ≠ 1

def rank (u : Tune A) := normD (used u)

lemma used_sub (u : Tune A) : used u ⊆ A := filter_subset _ _

lemma mem_used (u : Tune A) (p : A) : p.val ∈ used u ↔ u p ≠ 1 := by
  simp [used,p.property]

lemma tone_apply (u : Tune A) (x : O) :
    tone u x = ∏ p : A, u p (resMap p.val x) := rfl

lemma tone_mul (u v : Tune A) : tone (u*v) = tone u * tone v := by
  ext x
  simp only [tone_apply,mul_apply,Pi.mul_apply,prod_mul_distrib]

lemma tone_one (A : Row) : tone (1 : Tune A) = 1 := by
  ext x
  simp [tone_apply]

lemma tone_surj (hp : ∀ p ∈ A, Prime p) :
    Function.Surjective (readout A) :=
  cubeMap_surj _ _ (resIdeal_coprime hp)

lemma tone_lone (hp : ∀ p ∈ A, Prime p) (p : A) (t : ResField p.val) :
    ∃ x : O, ∀ u : Tune A, tone u x = u p t := by
  let z : packet A := Function.update 0 p t
  obtain ⟨x,hx⟩ := tone_surj hp z
  refine ⟨x,fun u => ?_⟩
  change (∏ q : A, u q (readout A x q)) = _
  rw [hx,prod_eq_single_of_mem p (mem_univ _)]
  · simp [z]
  intro q _ h
  simp [z,h]

lemma tone_inj (hp : ∀ p ∈ A, Prime p) : Function.Injective (tone (A:=A)) := by
  intro u v he
  funext p
  ext t
  obtain ⟨x,hx⟩ := tone_lone hp p t
  rw [← hx u,he,hx]

end
end Sixteen.Front.High

end

section
-- Pitch
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}

def pitch {p : Ideal O} (u : Note p) : ℝ := if u=1 then 1 else prob p
def fare (u : Tune A) : ℝ := ∏ p : A, pitch (u p)

lemma pitch_nn {p : Ideal O} (u : Note p) : 0 ≤ pitch u := by
  unfold pitch
  split
  · exact zero_le_one
  exact prob_nn _

lemma fare_nn (u : Tune A) : 0 ≤ fare u := prod_nonneg fun _ _ => pitch_nn _

lemma fare_eq (u : Tune A) : fare u = 1 / (rank u:ℝ) := by
  rw [rank,normD,used,Nat.cast_prod,prod_filter,← prod_attach A]
  unfold fare
  rw [one_div,← prod_inv_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [pitch,prob,one_div]
  by_cases h : u p = 1
  · simp [h]
  simp [h]

lemma rank_pos (hp : ∀ p ∈ A, Prime p) (u : Tune A) : 0 < rank u :=
  prod_pos fun p h => absNorm_pos (hp _ (used_sub u h)).ne_zero

lemma tone_finite (hp : ∀ p ∈ A, Prime p) {u : Tune A} (h : rank u ≤ Q) :
    FinitePhase Q (tone u) := by
  let b := ∏ p ∈ used u, p
  have hb : b ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p (used_sub u h)).ne_zero
  have hn : b.absNorm = rank u := by rw [rank,normD,← map_prod]
  refine ⟨b,hb,hn.trans_le h,?_⟩
  intro x y he
  refine prod_congr rfl fun p _ => ?_
  by_cases hu : u p = 1
  · simp [hu]
  refine congrArg (u p) ((resMap_eq (hp _ p.property) x y).mpr ?_)
  have h₁ : b ≤ p.val := by
    unfold b
    rw [← mul_prod_erase _ _ ((mem_used u p).mpr hu)]
    exact Ideal.mul_le_left
  exact h₁ he

lemma tone_rank_mul (hp : ∀ p ∈ A, Prime p) (u v : Tune A) :
    rank (u*v) ≤ rank u * rank v := by
  have hh : used (u*v) ⊆ used u ∪ used v := by
    intro p h
    let i : A := ⟨p,used_sub _ h⟩
    have he := (mem_used (u*v) i).mp h
    change i.val ∈ used u ∪ used v
    rw [mem_union,mem_used,mem_used]
    by_contra! hh
    exact he (by rw [Pi.mul_apply,hh.1,hh.2,one_mul])
  refine (normD_mono hp (union_subset (used_sub u) (used_sub v)) hh).trans ?_
  have hn : 1 ≤ normD (used u ∩ used v) := prod_pos fun p h =>
    absNorm_pos (hp _ (used_sub _ (mem_inter.mp h).1)).ne_zero
  refine le_trans (Nat.le_mul_of_pos_right _ hn) ?_
  unfold rank normD
  rw [prod_union_inter]

end
end Sixteen.Front.High

end

section
-- NoteSum
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}

def play (d : Row) (y : O) (p : Ideal O) (χ : Note p) :=
  if (p ∈ d ↔ χ ≠ 1) then (pitch χ:ℂ) * χ (resMap p y) else 0

lemma note_full {p : Ideal O} (hp : Prime p) (y : O) :
    (∑ χ : Note p, (prob p:ℂ) * χ (resMap p y)) = (pulse p y:ℂ) := by
  have he := AddChar.expect_apply_eq_ite (resMap p y)
  rw [Fintype.expect_eq_sum_div_card,AddChar.card_eq,resField_card hp] at he
  rw [← mul_sum,prob,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
    one_div,inv_mul_eq_div]
  simpa [pulse,resMap_zero hp,apply_ite Complex.ofReal] using he

lemma play_off {p : Ideal O} (h : p ∉ d) (y : O) : ∑ χ : Note p, play d y p χ = 1 := by
  simp [play,h,pitch]

lemma play_on {p : Ideal O} (hp : Prime p) (h : p ∈ d) (y : O) :
    ∑ χ : Note p, play d y p χ = (pulse p y:ℂ) - prob p := by
  have he (χ : Note p) :
      play d y p χ = (prob p:ℂ) * χ (resMap p y) - (if χ=1 then (prob p:ℂ) else 0) := by
    by_cases hh : χ=1 <;> simp [play,pitch,h,hh]
  simp only [he,sum_sub_distrib,note_full hp]
  simp

lemma score_on (hp : ∀ p ∈ A, Prime p) (hd : d ⊆ A) (y : O) :
    (ram d (divisors A y):ℂ) = ∏ p : A, ∑ χ : Note p.val, play d y p.val χ := by
  rw [ram,Complex.ofReal_prod]
  change _ = ∏ p ∈ A.attach, ∑ χ : Note p.val, play d y p.val χ
  rw [prod_attach A (fun p => ∑ χ : Note p, play d y p χ)]
  refine Eq.trans ?_ (prod_subset hd (fun p _ h => play_off h y))
  refine prod_congr rfl fun p h => ?_
  rw [play_on (hp _ (hd h)) h,Complex.ofReal_sub]
  simp [point,divisors,hd h,pulse]

end
end Sixteen.Front.High

end
