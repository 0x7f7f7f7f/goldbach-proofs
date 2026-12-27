import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup036

-- SPDX-License-Identifier: Apache-2.0

section
-- MeanTrace
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → V → ℝ} {M : ℝ}

lemma single_trace (hp : Compression H r) (hm : ∀ x, 0 ≤ μ x)
    (v : V) (e : Ω → Ω) (h : Mirror μ X v e)
    (hb : avg μ (fun x => (X x v-X (e x) v)^(2*(s+1))) ≤ M) :
    4*avg μ (fun x => X x v*localPower H (pinch H (X x)) (2*s+1) v) ≤
      penalty s r*M + 2*avg μ (fun x => localPower H (pinch H (X x)) (2*(s+1)) v) := by
  have hg := h.cancel (fun y => localPower H (pinch H y) (2*s+1) v)
  have hc := avg_swap h.twice h.law (fun x => localPower H (pinch H (X x)) (2*(s+1)) v)
  have hr := hp.pos
  have hl := avg_mono hm (fun x => replace_bound H v hr (hp.small v) (h.rest x) s)
  rw [hg,avg_add,avg_factor,avg_add,hc] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hb (show 0 ≤ penalty s r by
    unfold penalty; positivity)]

theorem concentration (hp : Compression H r) (hm : ∀ x, 0 ≤ μ x)
    (hs : ∀ v : V, ∃ e : Ω → Ω, Mirror μ X v e ∧
      avg μ (fun x => (X x v-X (e x) v)^(2*(s+1))) ≤ M) :
    2 * avg μ (fun x => pulse H (X x) (2*(s+1))) ≤
      Fintype.card V * (penalty s r*M) := by
  have h (v : V) :
      4*avg μ (fun x => X x v*localPower H (pinch H (X x)) (2*s+1) v) ≤
      penalty s r*M + 2*avg μ (fun x => localPower H (pinch H (X x)) (2*(s+1)) v) := by
    obtain ⟨e,he,hb⟩ := hs v
    exact single_trace hp hm v e he hb
  have hl := sum_le_sum (s:=univ) (fun v _ => h v)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,
    avg_sums,avg_sums] at hl
  have he (x : Ω) : ∑ v, X x v*localPower H (pinch H (X x)) (2*s+1) v =
      pulse H (X x) (2*(s+1)) := by
    rw [show 2*(s+1)=2*s+1+1 by omega,pulse_terms]
  have he' (x : Ω) : ∑ v, localPower H (pinch H (X x)) (2*(s+1)) v =
      pulse H (X x) (2*(s+1)) := by
    rw [show 2*(s+1)=2*s+1+1 by omega,hp.total]
  simp_rw [he,he'] at hl
  linarith only [hl]

end
end Sixteen.Front.Project

end

section
-- IndependentDraw
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}
variable {Z : Type*} [Fintype Z] {μ : Z → ℝ} {p : V → ℝ} {u : Z → ℝ}

structure Law (μ : Z → ℝ) : Prop where
  nn : ∀ z, 0 ≤ μ z
  total : ∑ z, μ z = 1

def repeatLaw (μ : Z → ℝ) (x : V → Z) := ∏ i, μ (x i)
def exchange (v : V) (x : (V → Z) × Z) := (Function.update x.1 v x.2, x.1 v)
def reserve (μ : Z → ℝ) (x : (V → Z) × Z) := repeatLaw μ x.1 * μ x.2
def observed (p : V → ℝ) (u : Z → ℝ) (x : (V → Z) × Z) (v : V) := p v*u (x.1 v)

lemma avg_prod (μ : Z → ℝ) (f : V → Z → ℝ) :
    avg (repeatLaw μ) (fun x : V → Z => ∏ i, f i (x i)) = ∏ i, avg μ (f i) := by
  simp only [avg,repeatLaw,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => μ z * f i z)).symm

lemma Law.power (h : Law μ) : Law (repeatLaw μ : (V → Z) → ℝ) := by
  refine ⟨fun x => prod_nonneg fun _ _ => h.nn _,?_⟩
  simpa [avg,h.total] using avg_prod μ (fun (_ : V) _ => 1)

lemma Law.one_draw (h : Law μ) (v : V) (g : Z → ℝ) :
    avg (repeatLaw μ) (fun x => g (x v)) = avg μ g := by
  let f (i : V) (z : Z) := if i = v then g z else 1
  have hp (x : V → Z) : g (x v) = ∏ i, f i (x i) := by simp [f]
  have hh (i : V) : avg μ (f i) = if i = v then avg μ g else 1 := by
    by_cases he : i = v <;> simp [he,avg,f,h.total]
  simp_rw [hp]
  rw [avg_prod]
  simp [hh]

lemma Law.reserve_nn (h : Law μ) (x : (V → Z) × Z) : 0 ≤ reserve μ x :=
  mul_nonneg (h.power.nn x.1) (h.nn _)

lemma Law.drop (h : Law μ) (g : (V → Z) → ℝ) :
    avg (reserve μ) (fun x => g x.1) = avg (repeatLaw μ) g := by
  rw [avg,avg,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [reserve,← Finset.sum_mul,← Finset.mul_sum,h.total,mul_one]

lemma mirror_exchange (h : avg μ u = 0) (p : V → ℝ) (v : V) :
    Mirror (reserve μ) (observed p u) v (exchange v) := by
  constructor
  · rintro ⟨x,z⟩
    simp [exchange]
  · rintro ⟨x,z⟩
    unfold reserve exchange repeatLaw
    dsimp only
    rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i => μ (x i))
      (mem_univ v),Function.update_self]
    have he : ∀ i ∈ univ.erase v, μ (Function.update x v z i) = μ (x i) :=
      fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [prod_congr rfl he]
    ring
  · intro x j hj
    simp [observed,exchange,Function.update_of_ne hj]
  intro f
  rw [avg,Fintype.sum_prod_type]
  refine sum_eq_zero fun x _ => ?_
  simp only [reserve,observed,exchange,Function.update_self]
  have he := congrArg (fun a => repeatLaw μ x*p v*a*f (fun j => p j*u (x j))) h
  simp only [avg,Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun _ _ => by ring_nf; rfl

end
end Sixteen.Front.Project

end

section
-- DrawMoment
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}
variable {Z : Type*} [Fintype Z] {μ : Z → ℝ} {p : V → ℝ} {u : Z → ℝ} {M : ℝ}

lemma diff_even (x y : ℝ) (n : ℕ) :
    (x-y)^(2*n) ≤ 2^(2*n)*(x^(2*n)+y^(2*n)) := by
  rw [← doubled (x-y),← doubled x,← doubled y]
  rcases le_total |x| |y| with h|h
  · have he : |x-y| ≤ 2*|y| := by linarith only [abs_sub x y,h]
    refine (pow_le_pow_left₀ (abs_nonneg _) he (2*n)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have he : |x-y| ≤ 2*|x| := by linarith only [abs_sub x y,h]
  refine (pow_le_pow_left₀ (abs_nonneg _) he (2*n)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma diff_moment (h : Law μ) (hu : avg μ u = 0) (hp : ∀ v, |p v| ≤ 1)
    (hs : avg μ (fun z => (u z)^(2*s)) ≤ M) (v : V) :
    avg (reserve μ) (fun x => (observed p u x v-observed p u (exchange v x) v)^(2*s)) ≤
      2^(2*s)*(M+M) := by
  have he := mirror_exchange hu p v
  have hr := avg_swap he.twice he.law (fun x => observed p u x v ^ (2*s))
  have hv : avg (reserve μ) (fun x => (observed p u x v)^(2*s)) ≤ M := by
    refine le_trans ?_ hs
    rw [← h.one_draw v (fun z => u z ^ (2*s)), ← h.drop]
    refine avg_mono h.reserve_nn fun x => ?_
    rw [observed,mul_pow,← doubled (p v),← doubled (u _)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (hp _))
  refine (avg_mono h.reserve_nn
    (fun x => diff_even (observed p u x v) (observed p u (exchange v x) v) s)).trans ?_
  rw [avg_factor,avg_add,hr]
  exact mul_le_mul_of_nonneg_left (add_le_add hv hv) (by positivity)

theorem independent_trace (hc : Compression H r) (h : Law μ)
    (hu : avg μ u = 0) (hp : ∀ v, |p v| ≤ 1)
    (hs : avg μ (fun z => (u z)^(2*(s+1))) ≤ M) :
    avg (repeatLaw μ) (fun x => pulse H (fun v => p v*u (x v)) (2*(s+1))) ≤
      Fintype.card V * (penalty s r * (2^(2*(s+1))*M)) := by
  have he := concentration hc h.reserve_nn (s:=s)
    (fun v => ⟨exchange v,mirror_exchange hu p v,diff_moment h hu hp hs v⟩)
  rw [← h.drop]
  change avg (reserve μ) (fun x => pulse H (observed p u x) (2*(s+1))) ≤ _
  linarith only [he]

end
end Sixteen.Front.Project

end

section
-- WalkMatch
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

variable {V Ω : Type*} {A : Finset (Ideal O)} {T : Finset V} {d : Finset (V × Ideal O)}
  {S : Finset Ω} {w : Ω → ℝ} {H : Ω → V → Finset (Ideal O)}
  {D : ℕ} {α ε m : ℝ}
variable {g : Row → ℝ} {L : ℝ} [Fintype V] [DecidableEq V]

theorem walk_match {n : ℕ} (hp : ∀ P ∈ A, Prime P) (hg : Centered A D L g)
    (b : Bool) (l : Slot n → V)
    (ha : PlaceApprox S w H (univ.image l) A ((D^2)^n) α ε) (hα : |α| ≤ 1)
    (hε : 0 ≤ ε) (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m) :
    |(∑ x ∈ S, w x * walk A g b l (H x)) - α * selIndependent A (walk A g b l)| ≤
      walkFee A g L n * (ε+m) := by
  have h₁ : (univ.image l).card ≤ 2*n :=
    card_image_le.trans (by simp [Slot])
  have h₂ : 1 ≤ (4096:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc := variance_nn hp g
  have h₃ : Real.exp ((2*(4096:ℝ)^n)^(univ.image l).card * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤
      Real.exp ((2*(4096:ℝ)^n)^(2*n) * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) h₂) h₁) (sum_nonneg fun _ _ => by positivity))
  unfold walkFee
  rw [mul_right_comm]

  have h := (walk_poly hp hg.level hg.poly b l).transfer h₂ (by positivity) ha hα hε hp hm hm₀
  exact h.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

lemma independent_cost {n : ℕ} (hs : RangeInfo A L) (hg : Centered A D L g)
    (b : Bool) (l : Slot n → V) :
    |selIndependent A (walk A g b l)| ≤ 2*L^walkPower n := by
  have hi : PlaceApprox (∅ : Finset Unit) (fun _ => 0) (fun _ _ => ∅) (univ.image l)
      A ((D^2)^n) 1 1 := by
    intro d _ _
    rw [sum_empty,zero_sub,abs_neg,one_mul]
    split
    · rw [abs_of_nonneg (primeMass_nonneg _)]
    · rw [abs_zero]; exact primeMass_nonneg _
  have hc : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ 1 := by
    intro P hP
    have hp : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hs.prime _ hP)
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have ht := walk_match hs.prime hg b l hi (by norm_num) zero_le_one hc zero_le_one
  rw [sum_empty,zero_sub,abs_neg,one_mul] at ht
  linarith only [ht,walk_cost hs.scale hs.size hs.prime hg n]

end
end Sixteen.Front.Sieve

end

section
-- StrongMiss
/- Generalizing the avoidance estimates in SelbergWalk, based on
   @zhengjieji, Seven Part023 (108bb05fa). -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Seven
noncomputable section

variable {I Ω : Type*} {S : Finset Ω} {ε : ℝ}

theorem strong_miss {B : ℝ} (hB : 1 ≤ B) (T : Finset I) (a : I → Ω → ℝ) (p : I → ℝ)
    (ha : ∀ i ∈ T, ∀ x ∈ S, a i x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i ∈ T, p i ∈ Set.Icc (0:ℝ) 1)
    (hε : 0 ≤ ε) {M : ℝ} (hM : 0 ≤ M) {w : Ω → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    {k : ℕ} (h : ∀ d ⊆ T, d.card ≤ k →
      |(∑ x ∈ S, w x * ∏ i ∈ d, a i x) - M * ∏ i ∈ d, p i| ≤
        ε * (M * ∏ i ∈ d, p i)) :
    |(∑ x ∈ S, w x * ∏ i ∈ T, (1-a i x)) - M * ∏ i ∈ T, (1-p i)| ≤
      M * (ε + 1/B^k) * ∏ i ∈ T, (1 + B*p i) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  induction T using Finset.induction_on generalizing k w M with
  | empty =>
    have he := h ∅ (by simp) (Nat.zero_le _)
    simp only [prod_empty,mul_one] at he ⊢
    apply he.trans
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM
  | @insert i T hi ih =>
    have hp' (j) (hj : j ∈ T) := hp j (mem_insert_of_mem hj)
    have ha' (j) (hj : j ∈ T) := ha j (mem_insert_of_mem hj)
    have hp₀ := (hp i (mem_insert_self _ _)).1
    have ha₀ (x) (hx : x ∈ S) := (ha i (mem_insert_self _ _) x hx).1
    cases k with
    | zero =>
      have he := h ∅ (by simp) (Nat.zero_le _)
      simp only [prod_empty,mul_one] at he
      have hl : 0 ≤ ∑ x ∈ S, w x * ∏ j ∈ insert i T, (1-a j x) :=
        sum_nonneg fun x hx => mul_nonneg (hw x hx) (prod_nonneg fun j hj =>
          sub_nonneg.mpr (ha j hj x hx).2)
      have hu : (∑ x ∈ S, w x * ∏ j ∈ insert i T, (1-a j x)) ≤ ∑ x ∈ S,w x :=
        sum_le_sum fun x hx => mul_le_of_le_one_right (hw x hx) (prod_le_one₀
          (fun j hj => sub_nonneg.mpr (ha j hj x hx).2) (fun j hj =>
            sub_le_self _ (ha j hj x hx).1))
      have hb : 0 ≤ M * ∏ j ∈ insert i T, (1-p j) :=
        mul_nonneg hM (prod_nonneg fun j hj => sub_nonneg.mpr (hp j hj).2)
      have hc : M * (∏ j ∈ insert i T, (1-p j)) ≤ M :=
        mul_le_of_le_one_right hM (prod_le_one₀ (fun j hj => sub_nonneg.mpr (hp j hj).2)
          (fun j hj => sub_le_self _ (hp j hj).1))
      rw [pow_zero,div_one]
      apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ M*(ε+1))
        (one_le_prod₀ (fun j hj => le_add_of_nonneg_right
          (mul_nonneg (zero_le_one.trans hB) (hp j hj).1))))
      exact abs_le.mpr ⟨by nlinarith,by nlinarith [(abs_le.mp he).2]⟩
    | succ k =>
      have h₁ := ih ha' hp' hM hw (k := k+1) (fun d hd => h d (hd.trans (subset_insert _ _)))
      have h₂ := ih ha' hp' (mul_nonneg hM hp₀)
        (w := fun x => w x * a i x) (fun x hx => mul_nonneg (hw x hx) (ha₀ x hx))
        (k := k) (by
          intro d hd hk
          have hni : i ∉ d := fun hh => hi (hd hh)
          have h' := h (insert i d) (insert_subset_insert i hd)
            (by rw [card_insert_of_notMem hni]; exact Nat.succ_le_succ hk)
          simpa only [prod_insert hni,← mul_assoc] using h')
      have he : (∑ x ∈ S,w x * ∏ j ∈ insert i T,(1-a j x)) -
          M * ∏ j ∈ insert i T, (1-p j) =
          ((∑ x ∈ S,w x * ∏ j ∈ T,(1-a j x)) - M * ∏ j ∈ T,(1-p j)) -
          ((∑ x ∈ S,w x * a i x * ∏ j ∈ T,(1-a j x)) - M*p i * ∏ j ∈ T,(1-p j)) := by
        simp only [prod_insert hi,sub_mul,one_mul,mul_sub,sum_sub_distrib,← mul_assoc]
        ring
      rw [he,prod_insert hi]
      apply ((abs_sub _ _).trans (add_le_add h₁ h₂)).trans

      have h₀ : 0 < B := by linarith
      have hcost : ε + 1/B^k ≤ B*(ε + 1/B^(k+1)) := by
        rw [mul_add,pow_succ,← mul_div_assoc,mul_one,mul_comm (B^k),show B / (B * B^k) = 1 / B^k by field_simp]
        exact add_le_add_left (le_mul_of_one_le_left hε hB) _
      have hg : 0 ≤ ∏ j ∈ T, (1 + B*p j) :=
        prod_nonneg fun j hj => add_nonneg zero_le_one (mul_nonneg h₀.le (hp' j hj).1)
      refine (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (mul_nonneg hM hp₀)) hg) _).trans_eq ?_
      ring

end
end Sixteen.Front.Sieve

end

section
-- StrongCRT
/- Generalizing the avoidance estimates in SelbergWalk, based on
   @zhengjieji, Seven Part023 (108bb05fa). -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Seven
noncomputable section

variable {Ω P : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : P → Type*}
  [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
  {a : Ω → ∀ p, F p} {T : Finset P} {ε : ℝ}

def strongCost (q : ℕ) (F : P → Type*) [∀ i, Fintype (F i)] (R : ∀ p, Finset (F p))
    (J : Finset P) (ε : ℝ) (k : ℕ) : ℝ :=
  (ε + 1/(q:ℝ)^k) * ∏ p ∈ J, (1 + q * (((R p).card:ℝ)/Fintype.card (F p)))

lemma strongCost_nonneg (q : ℕ) (R : ∀ p, Finset (F p)) (J : Finset P) (k : ℕ)
    (hε : 0 ≤ ε) : 0 ≤ strongCost q F R J ε k := by
  unfold strongCost
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem strong_CRT {q : ℕ} (hq : 1 ≤ q) {J : Finset P} {k : ℕ} (hε : 0 ≤ ε)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hd : Disjoint T J)
    (h : ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (T ∪ d) ε)
    (y : ∀ p,F p) (R : ∀ p, Finset (F p)) :
    |(∑ x ∈ S, w x * (if ∀ p ∈ T, a x p = y p then 1 else 0) * avoids J R a x) -
      (∏ p ∈ T, 1/(Fintype.card (F p):ℝ)) * noHitMass F R J| ≤
      (∏ p ∈ T, 1/(Fintype.card (F p):ℝ)) * strongCost q F R J ε k := by
  let p (i : P) := ((R i).card:ℝ)/Fintype.card (F i)
  let χ (i : P) (x : Ω) : ℝ := if a x i ∈ R i then 1 else 0
  let g (x : Ω) : ℝ := if ∀ p ∈ T, a x p = y p then 1 else 0
  let M := ∏ i ∈ T, 1/(Fintype.card (F i):ℝ)
  have hp (i) (_ : i ∈ J) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold p; positivity,
      div_le_one_of_le₀ (by exact_mod_cast card_le_univ (R i)) (by positivity)⟩
  have hχ (i) (_ : i ∈ J) (x) (_ : x ∈ S) : χ i x ∈ Set.Icc (0:ℝ) 1 := by
    unfold χ
    split <;> simp
  have hg (x) (hx : x ∈ S) : 0 ≤ w x * g x :=
    mul_nonneg (hw x hx) (by unfold g; split <;> simp)
  unfold strongCost noHitMass
  rw [← mul_assoc M]
  apply strong_miss (by exact_mod_cast hq : 1 ≤ (q:ℝ)) J χ p hχ hp hε (prod_nonneg fun _ _ => by positivity) hg
  intro d hd' hk
  let Q (i : P) := if i ∈ T then ({y i} : Finset (F i)) else R i
  have he₁ (x : Ω) :
      (∏ i ∈ T, if a x i ∈ Q i then (1:ℝ) else 0) = g x := by
    unfold g
    split
    · rename_i hy
      exact prod_eq_one fun i hi => by simp [Q,hi,hy i hi]
    · rename_i hy
      push Not at hy
      obtain ⟨i,hi,hne⟩ := hy
      exact prod_eq_zero hi (by simp [Q,hi,hne])
  have he₂ : (∏ i ∈ T, ((Q i).card:ℝ)/Fintype.card (F i)) = M :=
    prod_congr rfl fun i hi => by simp [Q,hi]
  have he₃ (i) (hi : i ∈ d) : Q i = R i :=
    ite_eq_right (disjoint_right.mp hd (hd' hi))
  have he₄ (x : Ω) :
      (∏ i ∈ d, if a x i ∈ Q i then (1:ℝ) else 0) = ∏ i ∈ d,χ i x :=
    prod_congr rfl fun i hi => by simp only [he₃ i hi,χ]
  have he₅ : (∏ i ∈ d, ((Q i).card:ℝ)/Fintype.card (F i)) = ∏ i ∈ d,p i :=
    prod_congr rfl fun i hi => by simp only [he₃ i hi,p]
  have h' := (h d hd' hk).subsets Q
  simpa only [prod_union (hd.mono_right hd'),he₁,he₂,he₄,he₅,← mul_assoc] using h'


end
end Sixteen.Front.Sieve

end

section
-- StrongPlace
/- Generalizing the avoidance estimates in SelbergWalk, based on
   @zhengjieji, Seven Part023 (108bb05fa). -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Seven
noncomputable section

variable {Ω V : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : Ideal O → Type*}
    [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    {a : Ω → ∀ P, F P} {y : V → ∀ P,F P} {J A : Finset (Ideal O)}
    {T : Finset V} {D E k n : ℕ} {ε : ℝ}
omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
private lemma largeHits_unique {d : Finset (V × Ideal O)} (hd : d ⊆ T ×ˢ A)
    (hy : ∀ P ∈ A, Set.InjOn (fun v => y v P) (↑T))
    {x : Ω} (hx : ∀ i ∈ d, placeHit i (largeHits A a y x)) :
    Set.InjOn (Prod.snd : V × Ideal O → Ideal O) ↑d := by
  rintro ⟨v,P⟩ hv ⟨u,Q⟩ hu he
  change P = Q at he
  subst Q
  have hv' := mem_product.mp (hd hv)
  have hu' := mem_product.mp (hd hu)
  exact Prod.ext (hy P hv'.2 hv'.1 hu'.1
    ((mem_filter.mp (hx _ hv)).2.symm.trans (mem_filter.mp (hx _ hu)).2)) rfl

omit [∀ P,Fintype (F P)] in
private lemma largeHits_class {d : Finset (V × Ideal O)} (hd : d ⊆ T ×ˢ A)
    (hi : Set.InjOn (Prod.snd : V × Ideal O → Ideal O) ↑d)
    (a : Ω → ∀ P,F P) (y : V → ∀ P,F P) :
    ∃ r : ∀ P,F P, ∀ x, hitAll placeHit d (largeHits A a y x) =
      if ∀ P ∈ placeSupport d, a x P = r P then (1:ℝ) else 0 := by
  have hh (P) (hP : P ∈ placeSupport d) : ∃ i ∈ d, i.2 = P := mem_image.mp hP
  choose i hi₁ hi₂ using hh
  let r (P) := if hP : P ∈ placeSupport d then y (i P hP).1 P
    else Classical.choice (inferInstance : Nonempty (F P))
  have h (j) (hj : j ∈ d) : r j.2 = y j.1 j.2 := by
    have hP : j.2 ∈ placeSupport d := mem_image_of_mem Prod.snd hj
    have he : i j.2 hP = j := hi (hi₁ _ hP) hj (hi₂ _ hP)
    unfold r
    rw [dite_eq_left hP,he]
  refine ⟨r,fun x => ?_⟩
  have he : (∀ j ∈ d, placeHit j (largeHits A a y x)) ↔
      ∀ P ∈ placeSupport d, a x P = r P := by
    constructor
    · intro hx P hP
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
      rw [h j hj]
      exact (mem_filter.mp (hx j hj)).2
    · intro hx j hj
      exact mem_filter.mpr ⟨(mem_product.mp (hd hj)).2,
        (hx j.2 (mem_image_of_mem _ hj)).trans (h j hj)⟩
  simp only [hitAll,he]

variable [DecidableEq V]

theorem strong_place {q : ℕ} (hq : 1 ≤ q) (hp : ∀ P ∈ A, Prime P) (hJ : Disjoint A J)
    (hF : ∀ P ∈ A, Fintype.card (F P) = Ideal.absNorm P)
    (hy : ∀ P ∈ A, Set.InjOn (fun v => y v P) (↑T))
    (hw : ∀ x ∈ S, 0 ≤ w x) (hε : 0 ≤ ε)
    (h : ∀ t ⊆ A, (∏ P ∈ t,Ideal.absNorm P) ≤ D →
      ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (t ∪ d) ε) :
    PlaceApprox S (fun x => w x * avoids J (unitTargets T y) a x)
      (largeHits A a y) T A D (noHitMass F (unitTargets T y) J)
      (strongCost q F (unitTargets T y) J ε k) := by
  intro d hd hD
  have ht := placeSupport_subset hd
  split
  · rename_i hi
    obtain ⟨r,hr⟩ := largeHits_class hd hi a y
    have h' := strong_CRT hq hε hw (hJ.mono_left ht)
      (h _ ht ((placeSupport_norm hp hd).trans hD)) r (unitTargets T y)
    have he : (∏ P ∈ placeSupport d, 1/(Fintype.card (F P):ℝ)) =
        primeMass (placeSupport d) :=
      prod_congr rfl fun P hP => by rw [hF P (ht hP)]
    rw [he, mul_comm (primeMass _),mul_comm (primeMass _)] at h'
    simp only [hr]
    simpa only [mul_right_comm (w _)] using h'
  · rename_i hi
    have he (x : Ω) : hitAll placeHit d (largeHits A a y x) = 0 :=
      ite_eq_right (fun h => hi (largeHits_unique hd hy h))
    simp only [he,mul_zero,sum_const_zero,sub_zero,abs_zero]
    exact mul_nonneg (strongCost_nonneg q _ _ _ hε) (primeMass_nonneg _)
omit [∀ P,Nonempty (F P)] in
lemma strong_price {L : ℝ} (q : ℕ) (hs : SelScale L) (hp : ∀ P ∈ J, Prime P)
    (hJ : ∀ P ∈ J, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hF : ∀ P ∈ J, Fintype.card (F P) = Ideal.absNorm P) (hε : 0 ≤ ε)
    (T : Finset V) (hT : T.card ≤ 2*n) (y : V → ∀ P,F P) (k : ℕ) :
    strongCost q F (unitTargets T y) J ε k ≤ (ε + 1/(q:ℝ)^k)*L^(4*q*n) := by
  have h₁ := (hs.2 J hp hJ).1
  have h₂ : 0 < L := by linarith [hs.1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (b := Real.exp ((2*q*n:ℝ) * ∑ P ∈ J, 1/(Ideal.absNorm P:ℝ)))
  · rw [mul_sum,Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro P hP
    have ht : ((unitTargets T y P).card:ℝ) ≤ 2*n := by
      exact_mod_cast (show (unitTargets T y P).card ≤ 2*n from card_image_le.trans hT)
    rw [hF P hP,add_comm]
    apply le_trans _ (Real.add_one_le_exp _)
    apply add_le_add_left
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · rw [← Real.exp_log h₂, ← Real.exp_nat_mul,Real.exp_le_exp]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2*q*n:ℝ))).trans_eq (by ring)

end
end Sixteen.Front.Sieve

end

section
-- WalkCompare
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

open Seven
variable {Ω V : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : Ideal O → Type*}
    [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    {a : Ω → ∀ P, F P} {y : V → ∀ P,F P} {J A : Finset (Ideal O)}
    {T : Finset V} {D E k n : ℕ} {ε : ℝ}
variable {g : Row → ℝ} {L m : ℝ}

variable [DecidableEq V] [Fintype V]

def strongGap (L : ℝ) (n k q : ℕ) (ε m : ℝ) :=
  (ε + 1/(q:ℝ)^k) * L^(4*q*n) + m

/-- Moments of the true residue model. Only the level, the number of
small-prime intersections, and the two displayed relative errors enter. -/
theorem walk_compare {q : ℕ} (hq : 1 ≤ q) (hs : SelScale L)
    (hp : ∀ P ∈ A, Prime P) (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hp' : ∀ P ∈ J, Prime P) (hJ : ∀ P ∈ J, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hd : Disjoint A J) (hg : Centered A D L g)
    (hF : ∀ P ∈ A ∪ J, Fintype.card (F P) = Ideal.absNorm P)
    (hy : ∀ P ∈ A, Function.Injective (fun v => y v P))
    (hw : ∀ x ∈ S, 0 ≤ w x) (hε : 0 ≤ ε)
    (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m)
    (h : ∀ t ⊆ A, (∏ P ∈ t,Ideal.absNorm P) ≤ (D^2)^n →
      ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (t ∪ d) ε)
    (b : Bool) (l : Slot n → V) :
    |models b S w (placeX J A g a y) (placeY J A g a y) l -
        noHitMass F (unitTargets (univ.image l) y) J * selIndependent A (walk A g b l)| ≤
      L^walkPower n * strongGap L n k q ε m := by
  let T := univ.image l
  have hT : T.card ≤ 2*n := card_image_le.trans (by simp [Slot])
  have h₁ := strong_place hq hp hd (fun P hP => hF P (mem_union_left _ hP))
    (T := T) (fun P hP => (hy P hP).injOn) hw hε h
  have ha := noHitMass_bounds (unitTargets T y) J
  have ha' := strongCost_nonneg q (unitTargets T y) J k hε
  have h₂ := walk_match hp hg b l h₁ (by rw [abs_of_nonneg ha.1]; exact ha.2)
    ha' hm hm₀
  rw [models]
  simp only [walk_places,← mul_assoc]

  have h₃ := strong_price q hs hp' hJ (fun P hP => hF P (mem_union_right _ hP)) hε T hT y k
  have h₄ : 0 < L := by linarith [hs.1]
  exact h₂.trans (mul_le_mul (walk_cost hs hA hp hg n) (add_le_add_left h₃ m)
    (add_nonneg ha' hm₀) (by positivity))

end
end Sixteen.Front.Sieve

end

section
-- RowDraw
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}

def atomLaw (A : Row) (z : ↥A.powerset) : ℝ := selLaw A z.val

lemma Law.atom (hp : ∀ P ∈ A, Prime P) : Law (atomLaw A) := by
  refine ⟨fun _ => selLaw_nonneg hp _,?_⟩
  have h := selMean_one A
  simp only [selMean,mul_one] at h
  exact (sum_attach A.powerset (selLaw A)).trans h

def rowStat (A : Row) (g : Row → ℝ) (i j : E) (z : E → ↥A.powerset) : ℝ :=
  g (z i).val*g (z j).val - if i = j then variance A g else 0

def lineSlot (n : ℕ) (i j : E) (k : Slot n) := if k.1 then j else i

lemma rowStat_moment (A : Row) (g : Row → ℝ) (i j : E) (n : ℕ) :
    avg (repeatLaw (atomLaw A)) (fun z => (rowStat A g i j z)^n) =
      selIndependent A (walk A g true (lineSlot n i j)) := by
  simp [avg,repeatLaw,atomLaw,rowStat,selIndependent,walk,model,lineSlot]

lemma rowStat_zero (hg : Centered A D L g) (i j : E) :
    avg (repeatLaw (atomLaw A)) (rowStat A g i j) = 0 := by
  have hi : ¬ regular true (lineSlot 1 i j) := by
    intro h
    obtain ⟨u,hu,_⟩ := h.2 rfl 0
    exact hu (Subsingleton.elim _ _)
  have hm := rowStat_moment A g i j 1
  simpa only [pow_one] using hm.trans (walk_irregular A g hg.mean hi)

lemma rowStat_bound (hs : RangeInfo A L) (hg : Centered A D L g) (i j : E) (n : ℕ) :
    avg (repeatLaw (atomLaw A)) (fun z => (rowStat A g i j z)^n) ≤ 2*L^walkPower n := by
  rw [rowStat_moment]
  exact (le_abs_self _).trans (independent_cost hs hg _ _)

def doubleSlot (l : Fin n → V) (i j : E) (k : Slot n) := (l k.2,lineSlot n i j k)

lemma double_moment (A : Row) (g : Row → ℝ) (i j : E) (l : Fin n → V) :
    selIndependent A (walk A g true (doubleSlot l i j)) =
    avg (repeatLaw (repeatLaw (atomLaw A))) (fun x => ∏ k, rowStat A g i j (x (l k))) := by
  unfold selIndependent avg
  refine Fintype.sum_equiv (Equiv.curry V E ↥A.powerset) _ _ fun x => ?_
  rw [Fintype.prod_prod_type]
  simp [rowStat,walk,model,doubleSlot,lineSlot,repeatLaw,atomLaw]

end
end Sixteen.Front.Project

end

section
-- SmallDraw
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {F : Ideal O → Type*} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : (V × E) → ∀ P, F P}

abbrev PrimeDraw (F : Ideal O → Type*) (J : Row) := (P : ↥J) → F P.val

def drawLaw (F : Ideal O → Type*) [∀ P, Fintype (F P)] (J : Row) (_ : PrimeDraw F J) : ℝ :=
  ∏ P : ↥J, (Fintype.card (F P.val):ℝ)⁻¹

lemma Law.draw (F : Ideal O → Type*) [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    (J : Row) : Law (drawLaw F J) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => by positivity, ?_⟩
  rw [show (∑ z, drawLaw F J z) =
      ∏ P : ↥J, ∑ _ : F P.val, (Fintype.card (F P.val):ℝ)⁻¹ from
    (Fintype.prod_sum (fun (P : ↥J) (_ : F P.val) => (Fintype.card (F P.val):ℝ)⁻¹)).symm]
  exact prod_eq_one fun P _ => by
    have h : (Fintype.card (F P.val):ℝ) ≠ 0 := by positivity
    simp [h]

def miss (R : ∀ P, Finset (F P)) (z : PrimeDraw F J) : ℝ :=
  if ∀ P, z P ∉ R P.val then 1 else 0

lemma miss_mass (R : ∀ P, Finset (F P)) (J : Row) :
    avg (drawLaw F J) (miss R) = noHitMass F R J := by
  let q (P : ↥J) (u : F P.val) : ℝ :=
    (Fintype.card (F P.val):ℝ)⁻¹ * (1 - if u ∈ R P.val then 1 else 0)
  have he (z : PrimeDraw F J) : drawLaw F J z * miss R z = ∏ P, q P (z P) := by
    simp only [drawLaw,q,prod_mul_distrib]
    congr 1
    by_cases h : ∀ P, z P ∉ R P.val
    · simp [miss,h]
    push Not at h
    obtain ⟨P,hP⟩ := h
    have hn : ¬ ∀ P, z P ∉ R P.val := fun h => h P hP
    rw [miss,ite_eq_right hn]
    exact (prod_eq_zero (mem_univ P) (by simp [hP])).symm
  rw [avg]
  simp_rw [he]
  rw [← Fintype.prod_sum q, noHitMass, ← prod_attach J]
  refine prod_congr rfl fun P _ => ?_
  unfold q
  have hp : (Fintype.card (F P.val):ℝ) ≠ 0 := by positivity
  rw [← Finset.mul_sum, sum_sub_distrib, ← sum_filter]
  simp [sub_mul,hp,div_eq_mul_inv,mul_comm]

end
end Sixteen.Front.Project

end

section
-- GatedDraw
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {F : Ideal O → Type*} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : (V × E) → ∀ P, F P}

def gate (y : (V × E) → ∀ P, F P) (i j : E) (z : PrimeDraw F J) (v : V) : ℝ :=
  if ∀ P, z P ≠ y (v,i) P.val ∧ z P ≠ y (v,j) P.val then 1 else 0

lemma gate_bound (i j : E) (z : PrimeDraw F J) (v : V) :
    |gate y i j z v| ≤ 1 := by
  unfold gate
  split <;> simp

lemma gate_product (y : (V × E) → ∀ P, F P) (i j : E) (z : PrimeDraw F J)
    (l : Fin n → V) :
    (∏ k, gate y i j z (l k)) = miss (unitTargets (univ.image (doubleSlot l i j)) y) z := by
  by_cases h : ∀ P, z P ∉ unitTargets (univ.image (doubleSlot l i j)) y P.val
  · rw [miss,ite_eq_left h]
    refine prod_eq_one fun k _ => ?_
    rw [gate,ite_eq_left]
    intro P
    exact ⟨fun he => h P (mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (false,k)),he.symm⟩),
      fun he => h P (mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (true,k)),he.symm⟩)⟩
  rw [miss,ite_eq_right h]
  push Not at h
  obtain ⟨P,hP⟩ := h
  obtain ⟨v,hv,he⟩ := mem_image.mp hP
  obtain ⟨⟨b,k⟩,_,rfl⟩ := mem_image.mp hv
  refine prod_eq_zero (mem_univ k) (ite_eq_right ?_)
  intro ht
  cases b
  · exact (ht P).1 he.symm
  · exact (ht P).2 he.symm

def mock (A : Row) (g : Row → ℝ) (y : (V × E) → ∀ P, F P) (i j : E) (z : PrimeDraw F J)
    (x : V → E → ↥A.powerset) (v : V) := gate y i j z v * rowStat A g i j (x v)

lemma mock_moment (J A : Row) (g : Row → ℝ) (y : (V × E) → ∀ P, F P) (i j : E)
    (l : Fin n → V) :
    avg (drawLaw F J) (fun z => avg (repeatLaw (repeatLaw (atomLaw A))) (fun x =>
      ∏ k, mock A g y i j z x (l k))) =
    noHitMass F (unitTargets (univ.image (doubleSlot l i j)) y) J *
      selIndependent A (walk A g true (doubleSlot l i j)) := by
  simp only [mock,prod_mul_distrib,gate_product,avg_factor,← double_moment]
  rw [← miss_mass]
  simp only [avg,Finset.sum_mul,mul_assoc]

end
end Sixteen.Front.Project

end

section
-- PulseCycle
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}

omit [DecidableEq V] in
lemma Compression.star (hp : Compression H r) : Hᴴ = H := by
  have hs := congrArg Matrix.conjTranspose hp.same
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hp.same] at hs
  exact hs.symm

lemma Compression.norm (hp : Compression H r) : ‖H‖ ≤ 1 := by
  have hs := l2_opNorm_conjTranspose_mul_self H
  rw [hp.same] at hs
  nlinarith

lemma entry_norm (Q : Matrix V V ℂ) (i j : V) : ‖Q i j‖ ≤ ‖Q‖ := by
  let e : EuclideanSpace ℂ V := EuclideanSpace.single j 1
  have hc := (PiLp.norm_apply_le ((EuclideanSpace.equiv V ℂ).symm (Q *ᵥ e)) i).trans
    (Q.l2_opNorm_mulVec e)
  simpa [e,Matrix.mulVec_single] using hc

def cycleWt (H : Matrix V V ℂ) [NeZero n] (l : Fin n → V) :=
  (∏ i, H (l i) (l (finRotate n i))).re

lemma cycleWt_bound (hp : Compression H r) [NeZero n] (l : Fin n → V) :
    |cycleWt H l| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => (entry_norm H _ _).trans hp.norm)

lemma pulse_cycle (hp : Compression H r) (f : V → ℝ) (n : ℕ) [NeZero n] :
    pulse H f n = ∑ l : Fin n → V, cycleWt H l * ∏ k, f (l k) := by
  rw [pulse,pinch,Matrix.mul_assoc,trace_mul_pow_comm_of_ne_zero _ _ (NeZero.ne n),
    Matrix.mul_assoc,hp.star,hp.idem,trace_cycle,Complex.re_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [diagX,Matrix.diagonal_mul,prod_mul_distrib,← Complex.ofReal_prod,
    Complex.re_ofReal_mul,cycleWt,mul_comm]

lemma s_pulse_cycle {Ω : Type*} (hp : Compression H r) (S : Finset Ω) (w : Ω → ℝ)
    (X : Ω → V → ℝ) (n : ℕ) [NeZero n] :
    ∑ x ∈ S, w x * pulse H (X x) n =
      ∑ l : Fin n → V, cycleWt H l * ∑ x ∈ S, w x * ∏ k, X x (l k) := by
  simp only [pulse_cycle hp,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by ring

lemma avg_pulse_cycle {Ω : Type*} [Fintype Ω] (hp : Compression H r) (w : Ω → ℝ)
    (X : Ω → V → ℝ) (n : ℕ) [NeZero n] :
    avg w (fun x => pulse H (X x) n) =
      ∑ l : Fin n → V, cycleWt H l * avg w (fun x => ∏ k, X x (l k)) :=
  s_pulse_cycle hp univ w X n

end
end Sixteen.Front.Project

end

section
-- PulseCompare
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {Ω U Z : Type*} [Fintype U] [Fintype Z] {S : Finset Ω} {w : Ω → ℝ}
  {X : Ω → V → ℝ} {Y : U → Z → V → ℝ} {ν : U → ℝ} {μ : Z → ℝ}

theorem pulse_compare (hp : Compression H r) [NeZero n]
    (he : ∀ l : Fin n → V, |(∑ x ∈ S, w x * ∏ k, X x (l k)) -
      avg ν (fun z => avg μ (fun u => ∏ k, Y z u (l k)))| ≤ ε) :
    (∑ x ∈ S, w x * pulse H (X x) n) ≤ avg ν (fun z =>
      avg μ (fun u => pulse H (Y z u) n)) + (Fintype.card V:ℝ)^n * ε := by
  rw [← sub_le_iff_le_add']
  simp only [s_pulse_cycle hp,avg_pulse_cycle hp,← avg_sums,avg_factor]
  rw [← sum_sub_distrib]
  have hcard : (Fintype.card V:ℝ)^n * ε = ∑ _ : Fin n → V, ε := by
    simp [Fintype.card_fun]
  rw [hcard]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cycleWt_bound hp l)).trans (he l)

lemma Law.avg_le {B : ℝ} {f : U → ℝ} (hν : Law ν) (hf : ∀ z, f z ≤ B) :
    avg ν f ≤ B := by
  refine (avg_mono hν.nn (g:=fun _ => B) hf).trans ?_
  rw [avg,← Finset.sum_mul,hν.total,one_mul]

def iidPrice (N : ℕ) (r L : ℝ) (s : ℕ) :=
  N * (penalty s r * (2^(2*(s+1))*(2*L^walkPower (2*(s+1)))))

variable {F : Ideal O → Type*} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : (V × E) → ∀ P, F P}

theorem pulse_mock (hp : Compression H r) (hs : RangeInfo A L)
    (hg : Centered A D L g) (y : (V × E) → ∀ P, F P) (J : Row) (i j : E) (s : ℕ) :
    avg (drawLaw F J) (fun z => avg (repeatLaw (repeatLaw (atomLaw A)))
      (fun x => pulse H (mock A g y i j z x) (2*(s+1)))) ≤ iidPrice (Fintype.card V) r L s := by
  exact (Law.draw F J).avg_le fun z => independent_trace hp (Law.atom hs.prime).power
    (rowStat_zero hg i j) (gate_bound (y:=y) i j z) (rowStat_bound hs hg i j _)

end
end Sixteen.Front.Project

end

section
-- DrawCompare
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {F : Ideal O → Type*} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : (V × E) → ∀ P, F P}
variable {Ω : Type*} {S : Finset Ω} {w : Ω → ℝ} {a : Ω → ∀ P, F P}

structure Sample (A J : Row) (D n k : ℕ) (L ε m : ℝ) (S : Finset Ω)
    (w : Ω → ℝ) (a : Ω → ∀ P, F P) (y : (V × E) → ∀ P, F P) : Prop where
  large : RangeInfo A L
  small : RangeInfo J L
  separate : Disjoint A J
  size : ∀ P ∈ A ∪ J, Fintype.card (F P) = Ideal.absNorm P
  injective : ∀ P ∈ A, Function.Injective (fun v => y v P)
  nn : ∀ x ∈ S, 0 ≤ w x
  err : 0 ≤ ε
  price : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m
  size_nn : 0 ≤ m
  count : ∀ t ⊆ A, (∏ P ∈ t,Ideal.absNorm P) ≤ (D^2)^n →
      ∀ d ⊆ J, d.card ≤ k → Seven.CRTApprox S w F a (t ∪ d) ε

def entry (X Y : (V × E) → ℝ) (i j : E) (v : V) :=
  X (v,i) * X (v,j) - if i = j then Y (v,i) else 0

def sampler (A J : Row) (g : Row → ℝ) (a : Ω → ∀ P, F P) (y : (V × E) → ∀ P, F P)
    (i j : E) (x : Ω) := entry (placeX J A g a y x) (placeY J A g a y x) i j

lemma sampler_model (A J : Row) (g : Row → ℝ) (a : Ω → ∀ P, F P)
    (y : (V × E) → ∀ P, F P) (i j : E) (x : Ω) (l : Fin n → V) :
    (∏ k, sampler A J g a y i j x (l k)) =
      model true (placeX J A g a y x) (placeY J A g a y x) (doubleSlot l i j) := by
  simp [sampler,entry,model,doubleSlot,lineSlot]

lemma Sample.compare {q : ℕ} (hq : 1 ≤ q) (h : Sample A J D n k L ε m S w a y)
    (hg : Centered A D L g) (i j : E) (l : Fin n → V) :
    |(∑ x ∈ S, w x * ∏ k, sampler A J g a y i j x (l k)) -
      avg (drawLaw F J) (fun z => avg (repeatLaw (repeatLaw (atomLaw A)))
        (fun x => ∏ k, mock A g y i j z x (l k)))| ≤
    L^walkPower n * strongGap L n k q ε m := by
  simp only [sampler_model,mock_moment]
  exact walk_compare hq h.large.scale h.large.prime h.large.size h.small.prime
    h.small.size h.separate hg h.size h.injective h.nn h.err h.price h.size_nn
    h.count true (doubleSlot l i j)

def momentPrice (N : ℕ) (r L : ℝ) (s k q : ℕ) (ε m : ℝ) :=
  iidPrice N r L s + (N:ℝ)^(2*(s+1)) *
    (L^walkPower (2*(s+1)) * strongGap L (2*(s+1)) k q ε m)

theorem Sample.moment [Nonempty V] {q : ℕ} (hq : 1 ≤ q) (h : Sample A J D (2*(s+1)) k L ε m S w a y)
    (hp : Compression H r) (hg : Centered A D L g) (i j : E) :
    (∑ x ∈ S, w x * ‖pinch H (sampler A J g a y i j x)‖^(2*(s+1))) ≤
      momentPrice (Fintype.card V) r L s k q ε m := by
  refine le_trans (b:=∑ x ∈ S, w x * pulse H (sampler A J g a y i j x) (2*(s+1))) ?_ ?_
  · exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (trace_even (pinch_hermitian _ _) _) (h.nn x hx)
  exact (pulse_compare hp (h.compare hq hg i j)).trans
    (add_le_add_left (pulse_mock hp h.large hg y J i j s) _)

end
end Sixteen.Front.Project

end

section
-- ColumnNorm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {P : Matrix E E ℂ} {a b t R δ : ℝ} {X Y : V × E → ℝ}

lemma Compression.diagonal (hp : Compression H r) (v : V) : ‖H v v‖ ≤ r := by
  let ha := (Matrix.isHermitian_one : (1 : Matrix V V ℂ).IsHermitian)
  have hb : H v v = (breadth H v : ℂ) := by
    have h := spectral_formula H ha 0 v
    simpa only [pow_zero, Matrix.mul_one, mul_one, stripe_sum, hp.star, hp.idem] using h
  rw [hb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (breadth_nn _ _)]
  exact hp.small v

lemma Compression.pinch_le (hp : Compression H r) {f : V → ℝ} (h : 0 ≤ R)
    (hf : ∀ v, |f v| ≤ R) : ‖pinch H f‖ ≤ R := by
  have hdiag : ‖diagX f‖ ≤ R := by
    rw [diagX,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hf i
  unfold Project.pinch
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) hp.norm).trans ?_
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.norm).trans hdiag

def colProd (X : V × E → ℝ) (i j : E) (v : V) := X (v,i) * X (v,j)

lemma add_pinch (H : Matrix V V ℂ) (f g : V → ℝ) :
    pinch H (fun v => f v + g v) = pinch H f + pinch H g := by
  simp only [pinch,diagX,Complex.ofReal_add]
  rw [← Matrix.add_mul,← Matrix.mul_add,← Matrix.diagonal_add]

lemma Compression.col_norm (hp : Compression P a) (hh : Compression H b)
    (hr : 0 ≤ R) (hy : ∀ u, |Y u| ≤ R) (i j : E)
    (h : ‖pinch H (entry X Y i j)‖ ≤ t) :
    ‖P i j‖ * ‖pinch H (colProd X i j)‖ ≤ t + if i = j then a*R else 0 := by
  have h₁ := (entry_norm P i j).trans hp.norm
  by_cases he : i = j
  · subst j
    let f (v : V) := Y (v,i)
    have hi : colProd X i i = fun v => entry X Y i i v + f v := by
      funext v
      simp [entry,colProd,f]
    rw [ite_eq_left rfl,hi,add_pinch]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h)
      (mul_le_mul (hp.diagonal i) (hh.pinch_le hr (fun _ => hy _)) (norm_nonneg _) hp.pos.le)
  have he' : colProd X i j = entry X Y i j := by funext v; simp [entry,he,colProd]
  rw [he',ite_eq_right he,add_zero]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h

end
end Sixteen.Front.Project

end

section
-- ColumnForm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

/- The norm comparison uses the inner product argument in
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture/WedgeGeometry.lean,
   Goldbach community, commit d6fe13e96, Apache-2.0. -/
open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {P : Matrix E E ℂ} {a b t R δ : ℝ} {X Y : V × E → ℝ}

def sqVol (h : V → ℂ) : ℝ := ∑ v, ‖h v‖^2

lemma sqVol_nonneg (h : V → ℂ) : 0 ≤ sqVol h := sum_nonneg fun _ _ => sq_nonneg _

lemma inner_cost (h g : V → ℂ) :
    ‖star h ⬝ᵥ (H *ᵥ g)‖ ≤ ‖H‖ * ((sqVol h + sqVol g)/2) := by
  let Q : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm h
  let F : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm g
  let Z : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm (H *ᵥ g)
  have hp : inner ℂ Q Z = star h ⬝ᵥ (H *ᵥ g) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [← hp]
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (H.l2_opNorm_mulVec F) (norm_nonneg Q)).trans ?_)
  have hh : ‖Q‖^2 = sqVol h := Q.norm_sq_eq
  have hg : ‖F‖^2 = sqVol g := F.norm_sq_eq
  rw [← hh,← hg]
  nlinarith [mul_nonneg (norm_nonneg H) (sq_nonneg (‖Q‖ - ‖F‖))]

def byCol (g : V × E → ℂ) (i : E) (v : V) := g (v,i)

def colTerm (P : Matrix E E ℂ) (H : Matrix V V ℂ) (X : V × E → ℝ)
    (g : V × E → ℂ) (i j : E) :=
  P i j * (star (byCol g i) ⬝ᵥ (pinch H (colProd X i j) *ᵥ byCol g j))

lemma colTerm_cost (hp : Compression P a) (hh : Compression H b)
    (hr : 0 ≤ R) (hy : ∀ u, |Y u| ≤ R) (i j : E)
    (h : ‖pinch H (entry X Y i j)‖ ≤ t) (g : V × E → ℂ) :
    ‖colTerm P H X g i j‖ ≤ (t + if i = j then a*R else 0) *
      ((sqVol (byCol g i)+sqVol (byCol g j))/2) := by
  rw [colTerm,norm_mul]
  refine (mul_le_mul_of_nonneg_left (inner_cost _ _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp.col_norm hh hr hy i j h)
    (div_nonneg (add_nonneg (sqVol_nonneg _) (sqVol_nonneg _)) (by norm_num))

lemma col_sum (e : E → ℝ) (t b : ℝ) :
    (∑ i, ∑ j, (t + if i = j then b else 0) * ((e i + e j)/2)) =
    (Fintype.card E * t + b) * ∑ i, e i := by
  simp only [add_mul, sum_add_distrib, ite_mul,zero_mul, sum_ite_eq,
    mem_univ,ite_true,← Finset.mul_sum, ← sum_div, sum_const, card_univ,
    nsmul_eq_mul]
  ring

lemma col_total (g : V × E → ℂ) : ∑ i, sqVol (byCol g i) = sqVol g := by
  simp only [sqVol,byCol,Fintype.sum_prod_type]
  rw [sum_comm]

theorem total_cost (hp : Compression P a) (hh : Compression H b)
    (hr : 0 ≤ R) (hy : ∀ u, |Y u| ≤ R)
    (h : ∀ i j, ‖pinch H (entry X Y i j)‖ ≤ t) (g : V × E → ℂ) :
    ‖∑ i, ∑ j, colTerm P H X g i j‖ ≤ (Fintype.card E * t + a*R) * sqVol g := by
  rw [← col_total, ← col_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => colTerm_cost hp hh hr hy i j (h i j) g)

end
end Sixteen.Front.Project

end
