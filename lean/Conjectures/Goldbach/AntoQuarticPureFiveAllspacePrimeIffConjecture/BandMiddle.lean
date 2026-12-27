import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BandStart
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.OrderSupport
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MetricFacts
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UpperMoments
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Controlling the large multiplicities and putting the two local estimates together.
Adapted to the quartic ring by specialization of
@zhengjieji, Seven Parts 027 and 031, 108bb05fa (Apache-2.0).
-/


open Finset Seven.Window
open Real (exp exp_pos exp_neg exp_le_exp exp_one_lt_three exp_le_one_iff)
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Mid

variable {r w : ℕ} {J : Finset Label}

private lemma flags {Ω : Type*} {U : Finset Ω} (G : Ω → Finset Label)
    (hG : ∀ x,G x ⊆ J) {price : ℝ} (hp : 0 ≤ price)
    (h : ∀ T ⊆ J,T.card ≤ r^5 →
      (∑ x ∈ U, if T ⊆ G x then (1:ℝ) else 0) ≤
      2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))
    (hr : 100 ≤ r) (hj : (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r) :
    (((U.filter fun x => r^6 ≤ (G x).card).card):ℝ) ≤ exp (-((r:ℝ)^5))*price := by
  let F (T : Finset Label) (x : Ω) : ℝ :=
    if T ⊆ G x ∧ r^6 ≤ (G x).card then 1 else 0
  have aux (k : ℕ) : ∀ T ⊆ J,T.card+k ≤ r^5 →
      (∑ x ∈ U,F T x) ≤ (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k := by
    induction k with
    | zero =>
      intro T hT hc
      rw [pow_zero,mul_one]
      refine le_trans (sum_le_sum ?_) (h T hT hc)
      intro x _
      unfold F
      split_ifs <;> norm_num
      tauto
    | succ k ih =>
      intro T hT hc
      have he (x) (_ : x ∈ U) : (4*(r:ℝ))*F T x ≤ ∑ P ∈ J \ T,F (insert P T) x := by
        by_cases hf : T ⊆ G x ∧ r^6 ≤ (G x).card
        · have hs : G x \ T ⊆ J \ T :=
            fun _ ha => mem_sdiff.mpr ⟨hG _ (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
            (fun P _ _ => by unfold F; split <;> norm_num))
          rw [sum_congr rfl (fun P hP => show F (insert P T) x = 1 from ite_eq_left
            ⟨insert_subset (mem_sdiff.mp hP).1 hf.1,hf.2⟩),sum_const,nsmul_eq_mul,
            card_sdiff_of_subset hf.1,mul_one,show F T x = 1 from ite_eq_left hf,mul_one]
          have h₁ : r^5 ≤ r^6 := pow_le_pow_right₀ (by omega) (by decide)
          have h₂ : r ≤ r^5 := le_self_pow₀ (by omega) (by decide)
          have h₃ : 5*r^5 ≤ r^6 := by
            rw [show 6=5+1 by decide,pow_succ' r 5]
            exact Nat.mul_le_mul_right _ (by omega)
          exact_mod_cast (show 4*r ≤ (G x).card - T.card by omega)
        · rw [show F T x = 0 from ite_eq_right hf,mul_zero]
          exact sum_nonneg fun _ _ => by unfold F; split <;> norm_num
      have hh := sum_le_sum he
      rw [← Finset.mul_sum,sum_comm] at hh
      apply le_of_mul_le_mul_left _ (show 0 < 4*(r:ℝ) by positivity)
      refine hh.trans ?_
      let b := (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k
      refine le_trans (b:=∑ P ∈ J \ T,(1/(Ideal.absNorm P:ℝ))*b) ?_ ?_
      · refine sum_le_sum fun P hP => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hP
        refine (ih _ (insert_subset hp₁ hT) (by rw [card_insert_of_notMem hp₂]; omega)).trans_eq ?_
        rw [prod_insert hp₂]
        unfold b
        ring
      rw [← sum_mul]
      have h' := (sum_le_sum_of_subset_of_nonneg (show J \ T ⊆ J from sdiff_subset)
        (fun _ _ _ => by positivity)).trans hj
      refine (mul_le_mul_of_nonneg_right h' (show 0 ≤ b by unfold b; positivity)).trans_eq ?_
      unfold b
      ring
  have hh := aux (r^5) ∅ (empty_subset _) (by simp)
  simp only [F,empty_subset,true_and,sum_boole,prod_empty,mul_one] at hh
  refine hh.trans ?_
  have h₁ : (2:ℝ)*exp ((r:ℝ)^5) ≤ (4:ℝ)^(r^5) := by
    rw [← Nat.cast_pow,show exp ((r^5:ℕ):ℝ) = exp 1 ^ (r^5) by rw [← Real.exp_nat_mul,mul_one]]
    have hr' : 3 ≤ r^5 := le_trans (by omega : 3 ≤ r) (le_self_pow₀ (by omega) (by decide))
    have h₂ : (2:ℝ) ≤ (4/3:ℝ)^(r^5) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr')
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le (r^5))
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  rw [Real.exp_neg,div_pow,one_pow]
  calc
    _ = (2/(4:ℝ)^(r^5))*price := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [← one_div,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]; exact h₁) hp

variable {G I : Type} [AddCommGroup G] {F : Label → Type}
  [∀ P, AddCommGroup (F P)] [∀ P, Fintype (F P)] {q : ∀ P, G →+ F P}
  {S : Finset G}

lemma CRT.mono (hc : CRT q S J r) {A : Finset Label} (h : A ⊆ J) : CRT q S A r :=
  fun d hd hsize => hc d (hd.trans h) hsize

lemma CRT.count (hc : CRT q S J r) (hs : S.Nonempty)
    (hcar : ∀ P ∈ J, Fintype.card (F P) = P.absNorm)
    (T : Finset Label) (ht : T ⊆ J) (htc : T.card ≤ r^2400) :
    (∑ x ∈ S, if T ⊆ J.filter (fun P => pattern q P x) then (1:ℝ) else 0) ≤
      2*S.card*∏ P ∈ T,1/(P.absNorm:ℝ) := by
  let y : ∀ P, F P := fun _ => 0
  have he (x) : T ⊆ J.filter (fun P => pattern q P x) ↔ ∀ P ∈ T, residue q x P = y P :=
    ⟨fun h P hp => (mem_filter.mp (h hp)).2,fun h P hp => mem_filter.mpr ⟨ht hp,h P hp⟩⟩
  have h₃ : (∏ P ∈ T,1/(Fintype.card (F P):ℝ)) =
      ∏ P ∈ T,1/(P.absNorm:ℝ) :=
    prod_congr rfl fun P hP => by rw [hcar P (ht hP)]
  have h₄ := (abs_le.mp (hc T ht htc y)).2
  rw [h₃] at h₄
  simp only [he,mul_comm 2 (S.card:ℝ),mul_assoc (S.card:ℝ)]
  rw [← inv_mul_le_iff₀ (Nat.cast_pos.mpr hs.card_pos : (0:ℝ) < S.card), mul_sum]
  have hu : exp (-((r:ℝ)^2400)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  linarith only [h₄,mul_le_of_le_one_left
    (show 0 ≤ ∏ P ∈ T,1/(P.absNorm:ℝ) by positivity) hu]

private lemma powers {m n : ℕ} (hw : 1 ≤ w) (hr : w ≤ r) (hm : m ≤ n) :
    w^m ≤ r^n :=
  (pow_le_pow_right₀ hw hm).trans (Nat.pow_le_pow_left hr n)

lemma CRT.hits (hc : CRT q S J r) (hs : S.Nonempty)
    (hcar : ∀ P ∈ J, Fintype.card (F P) = P.absNorm)
    (hw : 100 ≤ w) (hr : w ≤ r) (hm : stepMass J ≤ (w:ℝ)^5) :
    ((S.filter fun x => w^30 ≤ Sift.hits (pattern q) J x).card:ℝ) ≤
      exp (-((w:ℝ)^25)) * S.card := by
  have hw₀ : 1 ≤ w := by omega
  have hwr : (w^5)^5 ≤ r^2400 := by
    rw [← pow_mul]
    exact powers hw₀ hr (by decide)
  have he := flags (U:=S) (J:=J) (r:=w^5) (price:=S.card)
    (fun x => J.filter fun P => pattern q P x) (fun _ => filter_subset _ _)
    (by positivity) (fun T ht htc => hc.count hs hcar T ht (htc.trans hwr))
    (hw.trans (le_self_pow₀ hw₀ (by decide))) (by rw [Nat.cast_pow];exact hm)
  simp only [Nat.cast_pow,← pow_mul,show 5*6=30 by decide,
    show 5*5=25 by decide] at he
  exact he

variable [Fintype G] [Fintype I] {π : Quad →+ G} {s : I → Quad}
    {f : G → ℂ} {R p Q a B v : ℝ}

def power (π : Quad →+ G) (s : I → Quad) (f : G → ℂ) (a : ℝ) (x : G) :=
  ‖signal π s f a x‖^2

lemma Ready.scarce (h : Ready π s f S R p Q w a)
    (hR : 0 ≤ R) (hS : S.Nonempty) (hsize : (S.card:ℝ) ≤ Q/p^2)
    (hcar : ∀ P ∈ J, Fintype.card (F P) = P.absNorm)
    (hr : w ≤ r) (hm : stepMass J ≤ (w:ℝ)^5) (hc : CRT q S J r) :
    ∃ E : Finset G, (∀ x ∉ E, (Sift.hits (pattern q) J x:ℝ) ≤ (w:ℝ)^30) ∧
      (∑ x ∈ E, power π s f a x) ≤ 4*exp (-(w:ℝ))*Q := by
  let E := univ.filter fun x => w^30 ≤ Sift.hits (pattern q) J x
  refine ⟨E,?_,h.sparse hR E ?_⟩
  · intro x hx
    have hh : Sift.hits (pattern q) J x < w^30 :=
      lt_of_not_ge fun hg => hx (mem_filter.mpr ⟨mem_univ _,hg⟩)
    exact_mod_cast hh.le
  have he : E ∩ S = S.filter (fun x => w^30 ≤ Sift.hits (pattern q) J x) := by
    ext x
    simp [E,and_comm]
  rw [he,mul_div_assoc]
  exact (hc.hits hS hcar (by exact_mod_cast h.radius) hr hm).trans
    (mul_le_mul_of_nonneg_left hsize (exp_pos _).le)

private lemma gain_cost (hv : 100 ≤ v) (hr : exp (v^4) ≤ (r:ℝ)) (hQ : 0 ≤ Q) :
    20*Q/(r:ℝ)^10 ≤ exp (-5*v^4)*Q := by
  have hr' := (exp_pos _).trans_le hr
  have hv' : 1 ≤ v := by linarith
  rw [mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ hQ
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hr 10) (exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_ofNat]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [hv,le_self_pow₀ hv' (by decide : 4 ≠ 0)]

variable [Nonempty I]

set_option maxHeartbeats 900000 in
lemma Ready.input (h : Ready π s f S R p Q w a)
    {A : ℕ → Finset Label} {k : ℕ}
    (hJ : Sift.seen A (k+1) ⊆ J) (hd : Disjoint (Sift.seen A k) (A k))
    (hprice : stepMass (A k) ≤ 1/4) (hb : (↑(k+1:ℕ):ℝ) ≤ v)
    (hbudget : Sift.Budget v w)
    (hρ : Sift.extra v ≤ primeDensity (Sift.seen A (k+1)))
    (hh : ((Sift.seen A (k+1)).card:ℝ)+1 ≤ exp (2*(2*v)^10000))
    (hr : 20000 ≤ (r:ℝ)) (hc : collisionCost 20000 ≤ r)
    (hθ : 1/(r:ℝ) ≤ a/4) (hθ' : 1 ≤ (a/4)^10*r)
    (hA : ((A k).card:ℝ) ≤ exp r)
    (hg : ∀ P ∈ A k, ∀ b, prob (fun i => q P (π (s i)) = b) ≤ 1/(r:ℝ)^40026)
    (hB : 0 ≤ B) (hs : ∀ i, ‖s i‖ ≤ B) (hR : (r:ℝ)^126*B ≤ R)
    (hS : S.Nonempty) (hsize : (S.card:ℝ) ≤ Q/p^2)
    (hcar : ∀ P ∈ J, Fintype.card (F P) = P.absNorm)
    (hp : ∀ P ∈ J, Prime P)
    (hm : stepMass (Sift.seen A (k+1)) ≤ (w:ℝ)^5)
    (hcrt : CRT q S J r)
    (hw : w ≤ r) (hwr : (r:ℝ)^20 ≤ exp w) (hvr : exp (v^4) ≤ (r:ℝ)) :
    Sift.Input (pattern q) A k (power π s f a) v w Q := by
  refine ⟨hbudget,hb,hρ,hh,fun P hP =>
    hp P (hJ (Sift.seen_sub A (by omega : k<k+1) hP)), hprice,?_,?_⟩
  · intro W hW D hD
    have hh' : W ∪ D ⊆ Sift.seen A (k+1) := by
      rw [Sift.seen_succ]
      exact union_subset_union hW hD
    have hu : stepMass (W ∪ D) ≤ (r:ℝ)^8 :=
      ((stepMass_mono hh').trans hm).trans
        ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hw : (w:ℝ) ≤ r) 5).trans
          (pow_le_pow_right₀ (by linarith) (by decide)))
    exact (screen_single q hr hc hθ hθ'
      ((Nat.cast_le.mpr (card_le_card hD)).trans hA)
      (fun P hP => hg P (hD hP)) hB hs hR hS hsize
      (fun P hP => hcar P (hJ (hh' hP))) (hd.mono hW hD) hu
      (hcrt.mono (hh'.trans hJ)) hw hwr h).trans (gain_cost hbudget.large hvr h.mass)
  · exact h.scarce (le_trans (by positivity) hR) hS hsize
      (fun P hP => hcar P (hJ hP)) hw hm (hcrt.mono hJ)

end Quartic5.Mid

end
end

section

/-!
A pre-sieve product with a small Fourier support. The product equals one on the input.
Adapted to the quartic ring by specialization of
@zhengjieji, Seven Parts 025 and 031, 108bb05fa (Apache-2.0).
-/


open Finset Seven
open Seven.Aux (bandSupport bandSupport_one stepW fourthRoot fourthRoot_pos fourthRoot_pow)
open Real (exp exp_pos exp_neg exp_le_exp exp_add log log_le_iff_le_exp one_le_exp)
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Mid

variable {G I : Type} [AddCommGroup G] {F : Label → Type}
  [∀ P, AddCommGroup (F P)] (q : ∀ P, G →+ F P)
  {J : Finset Label} {A : ℕ → Finset Label} {k l u : ℕ} {D : ℝ}

def factor (J : Finset Label) (x : G) : ℂ :=
  1 - ∑ P ∈ J, if pattern q P x then 1 else 0

def filterProd (A : ℕ → Finset Label) (k : ℕ) (x : G) : ℂ :=
  ∏ j ∈ range k, factor q (A j) x

lemma factor_card (J : Finset Label) (x : G) :
    factor q J x = ((1 - (Sift.hits (pattern q) J x:ℝ) : ℝ):ℂ) := by
  simp [factor,Sift.hits]

lemma filterProd_sq (A : ℕ → Finset Label) (k : ℕ) (x : G) :
    ‖filterProd q A k x‖^2 = Sift.raw (pattern q) A k x := by
  simp only [filterProd,Quartic5.metric_prod,← prod_pow,factor_card,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Sift.raw]

lemma filterProd_fixed {f : G → ℂ}
    (hf : ∀ P ∈ Sift.seen A k, ∀ x, f x ≠ 0 → q P x ≠ 0) (x : G) :
    filterProd q A k x * f x = f x := by
  by_cases h : f x = 0
  · simp [h]
  have he (j) (hj : j ∈ range k) : factor q (A j) x = 1 := by
    unfold factor
    rw [sub_eq_self]
    exact sum_eq_zero fun P hP => ite_eq_right (hf P (Sift.seen_sub A (mem_range.mp hj) hP) x h)
  rw [filterProd,prod_eq_one he,one_mul]

variable [Fintype G] [∀ P, Fintype (F P)]

lemma factor_support (J : Finset Label) :
    bandSupport (factor q J) (1 + ∑ P ∈ J, (Fintype.card (F P):ℝ)) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [show factor q ∅ = fun _ => 1 by funext; simp [factor],sum_empty,add_zero]
    exact bandSupport_one
  | @insert P J hP ih =>
    have he : factor q (insert P J) = fun x =>
        factor q J x - if pattern q P x then 1 else 0 := by
      funext x
      rw [factor,factor,sum_insert hP]
      ring
    rw [he,sum_insert hP,add_comm (Fintype.card (F P):ℝ),← add_assoc]
    exact ih.sub (bandSupport.flag (q P) 0)

lemma factor_budget {R : ℝ} (hR : 0 ≤ R)
    (hc : (J.card:ℝ) + 1 ≤ exp (2*R))
    (hp : ∀ P ∈ J, Fintype.card (F P) = P.absNorm ∧ log (P.absNorm:ℝ) ≤ R) :
    bandSupport (factor q J) (exp (4*R)) := by
  apply (factor_support q J).mono
  have h₁ : (∑ P ∈ J, (Fintype.card (F P):ℝ)) ≤ J.card * exp R := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun P hP => ?_
    have hh := hp P hP
    exact (log_le_iff_le_exp (by positivity)).mp (by rw [hh.1]; exact hh.2)
  have he := mul_le_mul_of_nonneg_right hc (exp_pos R).le
  rw [add_mul,one_mul,← exp_add] at he
  exact le_trans (by linarith only [h₁,he,one_le_exp hR] :
    1 + ∑ P ∈ J, (Fintype.card (F P):ℝ) ≤ exp (2*R+R)) (exp_le_exp.mpr (by linarith))

lemma filterProd_support {R : ℕ → ℝ}
    (h : ∀ j < k, 0 ≤ R j ∧ ((A j).card:ℝ)+1 ≤ exp (2*R j) ∧
      ∀ P ∈ A j, Fintype.card (F P) = P.absNorm ∧ log (P.absNorm:ℝ) ≤ R j) :
    bandSupport (filterProd q A k) (exp (∑ j ∈ range k, 4 * R j)) := by
  induction k with
  | zero =>
    rw [show filterProd q A 0 = fun _ => 1 by funext; simp [filterProd],range_zero,
      sum_empty,Real.exp_zero]
    exact bandSupport_one
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self _)
    have he : filterProd q A (k+1) = fun x =>
        filterProd q A k x * factor q (A k) x := by
      funext x
      exact prod_range_succ _ _
    rw [he,sum_range_succ,exp_add]
    exact (ih (fun j hj => h j (by omega))).mul (factor_budget q hk.1 hk.2.1 hk.2.2)

variable {ν : ℕ → ℕ}

structure Rows (A : ℕ → Finset Label) (ν : ℕ → ℕ) (k l u : ℕ) (D : ℝ) : Prop where
  disjoint : (↑(range k) : Set ℕ).PairwiseDisjoint A
  sorted : MonotoneOn ν (↑(range k) : Set ℕ)
  valid : ∀ b < k, ν b ∈ Ico l u ∧ b+1 ≤ 2^(ν b) ∧ stepMass (A b) ≤ 1/4 ∧
    A b ⊆ stepBand (Sift.seen A k) (ν b)
  bill : (∑ b ∈ range k,stepMass (A b)^2) ≤ D
  cost : (∑ b ∈ range k,4*stepLog (ν b+1)) ≤ D*stepLog u

lemma Rows.high (p : Rows A ν k l u D) {b : ℕ} (hb : b < k) :
    ∀ P ∈ Sift.seen A (b+1), log (Ideal.absNorm P) ≤ stepLog (ν b+1) := by
  intro P hP
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := p.sorted (mem_range.mpr (hi'.trans_lt hb)) (mem_range.mpr hb) hi'
  exact (stepBand_mem.mp ((p.valid i (hi'.trans_lt hb)).2.2.2 hp)).2.2.le.trans
    (stepLog_mono (Nat.succ_le_succ h))

lemma prefix_sub {b : ℕ} (hb : b < k) : Sift.seen A (b+1) ⊆ Sift.seen A k := by
  intro P hP
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  exact Sift.seen_sub A (lt_of_lt_of_le (mem_range.mp hi) hb) hp

variable {q} [Fintype I] {π : Quad →+ G} {s : I → Quad} {f : G → ℂ}
  {a Q H : ℝ}

lemma Rows.support (h : Rows A ν k l u D)
    (hcar : ∀ P ∈ Sift.seen A k, Fintype.card (F P) = P.absNorm)
    (hi : ∀ i < k, Sift.Input (pattern q) A i (power π s f a) ((2:ℝ)^(ν i)) (stepW (ν i)) Q) :
    bandSupport (filterProd q A k) (exp (D*stepLog u)) := by
  apply (filterProd_support q (R := fun b => stepLog (ν b+1)) ?_).mono
    (exp_le_exp.mpr h.cost)
  intro i hi'
  have hc := (hi i hi').size
  rw [stepLog_pow,pow_succ' (2:ℝ) (ν i)]
  have hm := Sift.seen_sub A (Nat.lt_succ_self i)
  refine ⟨by positivity, (add_le_add_left (Nat.cast_le.mpr (card_le_card hm)) _).trans hc,?_⟩
  intro P hP
  have hu := h.high hi' P (hm hP)
  rw [stepLog_pow,pow_succ' (2:ℝ) (ν i)] at hu
  exact ⟨hcar _ (Sift.seen_sub A hi' hP),hu⟩

omit [∀ P, Fintype (F P)] in
lemma Rows.estimate (h : Rows A ν k l u D)
    (hp : ∀ P ∈ Sift.seen A k, Prime P) (hQ : 0 ≤ Q)
    (he : (∑ x, power π s f a x) ≤ Q)
    (hi : ∀ i < k, Sift.Input (pattern q) A i (power π s f a) ((2:ℝ)^(ν i)) (stepW (ν i)) Q) :
    (∑ x, ‖filterProd q A k x * signal π s f a x‖^2) ≤
      primeDensity (Sift.seen A k) * exp (1+4*D) * (2*Q) := by
  simp only [norm_mul,mul_pow,filterProd_sq]
  have hh := Sift.accumulate (w:=power π s f a)
    (fun _ => sq_nonneg _) hQ h.disjoint h.bill hi
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [he])
    (mul_nonneg (primeDensity_pos hp).le (exp_pos _).le))

def Wide (π : Quad →+ G) (s : I → Quad) (f : G → ℂ) (a H Y : ℝ) : Prop :=
  ∀ W : Finset (AddChar G ℂ), (W.card:ℝ) ≤ exp H →
    Seven.fiberWeight f
      (univ.filter fun ξ => ∃ χ ∈ W, a/2 ≤ size π s (ξ-χ)) ≤ Y

variable [Nonempty I] {Y : ℝ}

theorem Rows.energy (h : Rows A ν k l u D)
    (ha : 0 < a) (hu : a ≤ 1) (hp : ∀ P ∈ Sift.seen A k, Prime P)
    (hcar : ∀ P ∈ Sift.seen A k, Fintype.card (F P) = P.absNorm)
    (hf : ∀ P ∈ Sift.seen A k, ∀ x, f x ≠ 0 → q P x ≠ 0)
    (hQ : 0 ≤ Q) (he : Mid.energy π s f a ≤ Q)
    (hi : ∀ i < k, Sift.Input (pattern q) A i (power π s f a) ((2:ℝ)^(ν i)) (stepW (ν i)) Q)
    (hh : D * stepLog u ≤ H) (hw : Wide π s f a H Y) (hy : 0 ≤ Y) :
    Mid.energy π s f a ^ 2 ≤
      Y * (primeDensity (Sift.seen A k) * exp (1+4*D) * (2*Q)) := by
  obtain ⟨W,hW,hJ⟩ := (h.support hcar hi).mono (exp_le_exp.mpr hh)
  exact (Seven.Aux.gateMass_cauchy f (size_mem π s) ha hu W (filterProd q A k)
    (filterProd_fixed q hf) hJ).trans (mul_le_mul (hw W hW)
      (h.estimate hp hQ ((signal_energy π s f ha hu).trans he) hi)
      (sum_nonneg fun _ _ => sq_nonneg _) hy)

end Quartic5.Mid

end
end

section

/-!
A uniform residue model for the auxiliary characters. At the zero ideal we
use a one-element quotient to keep the ambient family finite type at every
index. Only nonzero prime ideals are used for the estimates.
-/

open Finset
open Real (log exp exp_pos exp_add exp_nat_mul exp_le_exp log_le_iff_le_exp exp_log)
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Mid

open Quartic5.Field Supply Edge

def checked (P : Label) : Label := if P = ⊥ then ⊤ else P
lemma checked_eq {P : Label} (h : Prime P) : checked P = P :=
  ite_eq_right h.ne_zero

lemma checked_ne (P : Label) : checked P ≠ ⊥ := by
  unfold checked
  split
  · exact top_ne_bot
  exact ‹P ≠ ⊥›

abbrev LocalField (P : Label) := O ⧸ checked P

noncomputable instance fieldEnum (P : Label) : Fintype (LocalField P) := by
  let _ := (checked P).finiteQuotientOfFreeOfNeBot (checked_ne P)
  exact Fintype.ofFinite _

lemma field_card {P : Label} (h : Prime P) : Fintype.card (LocalField P) = P.absNorm := by
  rw [← Nat.card_eq_fintype_card,LocalField,← Ideal.absNorm_eq_natCard,checked_eq h]

def localMap (P : Label) : Quad →+ LocalField P :=
  (Ideal.Quotient.mk (checked P)).toAddMonoidHom.comp ofQuad

lemma localMap_eq {P : Label} (hp : Prime P) (x : Quad) (y : O) :
    localMap P x = Ideal.Quotient.mk (checked P) y ↔
    Ideal.Quotient.mk P (ofQuad x) = Ideal.Quotient.mk P y := by
  change Ideal.Quotient.mk (checked P) (ofQuad x) = _ ↔ _
  rw [checked_eq hp]

lemma localMap_zero {P : Label} (hp : Prime P) (x : Quad) :
    localMap P x = 0 ↔ ofQuad x ∈ P := by
  change Ideal.Quotient.mk (checked P) (ofQuad x) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,checked_eq hp]

lemma localMap_ne {P : Label} (hp : Prime P) (x : Quad)
    (hx : good x) (hlt : P.absNorm < (normForm x).natAbs) : localMap P x ≠ 0 := by
  intro he
  have hd : P.absNorm ∣ (normForm x).natAbs := by
    rw [← norm_eq, ← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le
      (by rw [Ideal.span_singleton_le_iff_mem]; exact (localMap_zero hp x).mp he)
  rcases (Nat.dvd_prime hx).mp hd with h|h
  · exact (not_lt_of_ge (two_le_absNorm_of_prime hp)) (by omega)
  · omega

def gridMap (N : ℕ) [NeZero N] (P : Label) : Grid N →+ LocalField P :=
  if h : Supply.level N ≤ checked P then
    (Ideal.Quotient.factor h).toAddMonoidHom.comp (Residue.project (N:=N) (m:=Supply.level N) le_rfl)
  else 0

variable {N T B : ℕ} [NeZero N] {J : Finset Label} {P : Label}

lemma gridMap_apply (hp : Prime P) (hd : P.absNorm ∣ N) (x : Quad) :
    gridMap N P (reduce N x) = localMap P x := by
  have hn : Supply.level N ≤ checked P := by
    rw [checked_eq hp,Supply.level,Ideal.span_singleton_le_iff_mem]
    obtain ⟨d,hd⟩ := hd
    rw [hd,Nat.cast_mul]
    exact P.mul_mem_right _ (Ideal.absNorm_mem P)
  rw [gridMap,dite_eq_left hn,AddMonoidHom.comp_apply,Residue.project_reduce]
  rfl

lemma gridMap_small (hn : T.factorial ∣ N) (hp : Prime P) (ht : P.absNorm ≤ T) (x : Quad) :
    gridMap N P (reduce N x) = localMap P x :=
  gridMap_apply hp ((Nat.dvd_factorial (CMGold.absNorm_pos hp.ne_zero) ht).trans hn) x

lemma grid_surjective (hn : T.factorial ∣ N) (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) :
    Function.Surjective (fun x : Quad => fun P : J => gridMap N P (reduce N x)) := by
  intro y
  choose u hu using fun P : J => Ideal.Quotient.mk_surjective (y P)
  obtain ⟨x,hx⟩ := Sieve.reduce_surjective (fun P hP => (hp P hP).1)
    (fun P : J => Ideal.Quotient.mk P.val (u P))
  refine ⟨x,funext fun P => ?_⟩
  change gridMap N P (reduce N x) = _
  obtain ⟨hP,hT⟩ := hp P P.property
  rw [gridMap_small hn hP hT,← hu P]
  exact (localMap_eq hP x _).mpr (congrFun hx P)

def centers (N B : ℕ) : Finset (Grid N) := (box4 B).image (reduce N)

omit [NeZero N] in
lemma grid_inj (hN : 2*B < N) : Set.InjOn (reduce N) (↑(box4 B) : Set Quad) := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  have hxr : ‖x‖ ≤ (B:ℝ) := box_mem.mp hx
  have hyr : ‖y‖ ≤ (B:ℝ) := box_mem.mp hy
  have hN' : 2*(B:ℝ) < N := by exact_mod_cast hN
  exact small_eq_zero ((norm_sub_le _ _).trans_lt (by linarith))
    (by rw [map_sub,hxy,sub_self])

omit [NeZero N] in
lemma centers_card (hN : 2*B < N) :
    ((centers N B).card:ℝ) = (2*(B:ℝ)+1)^4 := by
  rw [centers,card_image_of_injOn (grid_inj hN),cube_card]

lemma centers_nonempty (N B : ℕ) : (centers N B).Nonempty :=
  ⟨_,mem_image.mpr ⟨0,box_mem.mpr (by rw [norm_zero];positivity),rfl⟩⟩

lemma grid_discrepancy (hN : 2*B < N) (hn : T.factorial ∣ N)
    (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (y : ∀ P, LocalField P) :
    |(∑ x ∈ centers N B, ((centers N B).card:ℝ)⁻¹ *
      if ∀ P ∈ J, gridMap N P x = y P then 1 else 0) -
      ∏ P ∈ J, 1/(Fintype.card (LocalField P):ℝ)| ≤
      16 * (Sieve.period J:ℝ)/(2*B+1) := by
  choose u hu using fun P => Ideal.Quotient.mk_surjective (y P)
  have he (x : Quad) : (∀ P ∈ J, gridMap N P (reduce N x) = y P) ↔
      ∀ P : J, Ideal.Quotient.mk P.val (ofQuad x) = Ideal.Quotient.mk P.val (u P) := by
    rw [Subtype.forall]
    refine forall_congr' fun P => forall_congr' fun h => ?_
    obtain ⟨hP,hT⟩ := hp P h
    rw [gridMap_small hn hP hT,← hu P]
    exact localMap_eq hP x _
  have hc : (∏ P ∈ J, 1/(Fintype.card (LocalField P):ℝ)) =
      ∏ P ∈ J, 1/(P.absNorm:ℝ) :=
    prod_congr rfl fun P hP => by rw [field_card (hp P hP).1]
  rw [centers,card_image_of_injOn (grid_inj hN),sum_image (grid_inj hN),
    ← mul_sum,← div_eq_inv_mul,← expect_eq_sum_div_card,hc]
  simp_rw [he]
  exact Sieve.box_residue_error B (fun P hP => (hp P hP).1)
    (fun P : J => Ideal.Quotient.mk P.val (u P))

lemma period_pos (hp : ∀ P ∈ J, Prime P) : 0 < (Sieve.period J : ℝ) := by
  exact_mod_cast Finset.prod_pos fun P hP => CMGold.absNorm_pos (hp P hP).ne_zero

lemma field_prod (hp : ∀ P ∈ J, Prime P) :
    (∏ P ∈ J, 1/(Fintype.card (LocalField P):ℝ)) = 1/(Sieve.period J:ℝ) := by
  rw [Sieve.period, Nat.cast_prod, prod_div_distrib,prod_const_one]
  congr 1
  exact prod_congr rfl fun P hP => by rw [field_card (hp P hP)]

lemma period_le {R : ℝ} (hp : ∀ P ∈ J, (P.absNorm:ℝ) ≤ exp R) :
    (Sieve.period J:ℝ) ≤ exp (J.card * R) := by
  rw [Sieve.period,Nat.cast_prod,exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) hp

private lemma crt_margin {C R d p : ℝ}
    (hp : 0 < p) (hC : 0 < C) (hb : p ≤ exp (d*R))
    (hnum : log 16 + (2*R+1)*d ≤ log C) :
    16 * p / C ≤ exp (-d)*(1/p) := by
  have h : 16 * p ^ 2 * exp d ≤ C := by
    calc
      _ ≤ 16 * exp (d*R)^2 * exp d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb _) (by norm_num)) (exp_pos _).le
      _ = exp (log 16 + (2*R+1)*d) := by
        rw [show (2*R+1)*d = d*R + d*R + d by ring, exp_add,exp_add,exp_add,
          exp_log (by norm_num)]
        ring
      _ ≤ C := (Real.le_log_iff_exp_le hC).mp hnum
  rw [Real.exp_neg]
  have he : 0 < exp d := exp_pos _
  field_simp
  nlinarith only [h]

lemma grid_crt {r : ℕ} {R : ℝ} (hN : 2*B < N) (hn : T.factorial ∣ N)
    (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T ∧ (P.absNorm:ℝ) ≤ exp R)
    (hR : 0 ≤ R) (hnum : log 16 + (2*R+1)*(r:ℝ)^2400 ≤ log (2*B+1)) :
    CRT (gridMap N) (centers N B) J r := by
  intro d hd hc y
  have hp' : ∀ P ∈ d, Prime P := fun P hP => (hp P (hd hP)).1
  refine (grid_discrepancy hN hn (J:=d) (fun P hP =>
    ⟨hp' P hP,(hp P (hd hP)).2.1⟩) y).trans ?_
  rw [field_prod hp']
  refine crt_margin (period_pos hp') (by positivity) ?_ hnum
  refine (period_le (J:=d) (fun P hP => (hp P (hd hP)).2.2)).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hR

end Quartic5.Mid

end
end

section

/-!
Numerical budgets for local sampling and the pre-sieve.
Adapted to the quartic ring by specialization of
@zhengjieji, Seven Part031, 108bb05fa (Apache-2.0).
-/

open Finset Real Filter
open Seven.Aux (stepW stepR stepW_left stepR_left stepW_right stepR_right)
open scoped Classical
noncomputable section
namespace Quartic5.Mid
open Quartic5.Field

variable {i : ℕ}
private lemma budgets {v w r : ℝ} (hv : 100 ≤ v) (hw : exp v ≤ w)
    (hw' : w ≤ exp (v+1)) (hr : exp (v^4) ≤ r) :
    w ≤ r ∧ w^5 ≤ r ∧ (∀ θ : ℝ,1/w ≤ θ → 1/r ≤ θ/4 ∧ 1 ≤ (θ/4)^10*r) ∧
    20*w^32/r^10 ≤ exp (-5*v^4) := by
  have h₁ : 1 ≤ v := by linarith
  have h₂ : 100*v ≤ v^4 := by
    apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ v by linarith)).trans
    rw [← sq]
    exact pow_le_pow_right₀ h₁ (by decide)
  have hw₀ : 1 ≤ w := by linarith only [hv,hw,add_one_le_exp v]
  have hw₁ : 0 < w := zero_lt_one.trans_le hw₀
  have hr₀ : 0 < r := (exp_pos _).trans_le hr
  have hs : (4*w)^10 ≤ r := by
    have h₃ : 4 ≤ exp 3 := by linarith [add_one_le_exp 3]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h₃ hw' hw₁.le (exp_pos _).le) 10).trans
      (le_trans ?_ hr)
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith
  have h₄ := (le_self_pow₀ (by linarith : 1 ≤ 4*w) (by decide : 10 ≠ 0)).trans hs
  refine ⟨by linarith,?_,?_,?_⟩
  · exact (pow_le_pow_right₀ hw₀ (by decide : 5 ≤ 10)).trans
      ((pow_le_pow_left₀ hw₁.le (by linarith : w ≤ 4*w) 10).trans hs)
  · intro θ h
    have hp : 0 < θ := (one_div_pos.mpr hw₁).trans_le h
    have ht : 1/(4*w) ≤ θ/4 := by rw [mul_comm,← div_div]; gcongr
    refine ⟨(one_div_le_one_div_of_le (by positivity) h₄).trans ht,?_⟩
    rw [← div_le_iff₀ hr₀]
    refine (one_div_le_one_div_of_le (by positivity) hs).trans ?_
    rw [← one_pow 10,← div_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  · have h₅ : 20 ≤ exp 19 := by linarith [add_one_le_exp 19]
    have hh : 20*w^32/r^10 ≤ exp 19 * exp (v+1)^32 / exp (v^4)^10 := by gcongr
    apply hh.trans
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_sub,exp_le_exp]
    push_cast
    linarith

private lemma poly_room (k : ℕ) (D : ℝ) :
    ∀ᶠ v : ℝ in atTop, D*v^k ≤ exp (v/4) := by
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<4))).eventually
      (eventually_ge_atTop (D*4^k)),eventually_gt_atTop (0:ℝ)] with v h hv
  change D*4^k ≤ exp (v/4)/(v/4)^k at h
  rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num)] at h
  exact h

lemma stepTop : Tendsto (fun i : ℕ => (2:ℝ)^i) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

lemma next_budget :
    ∀ᶠ i : ℕ in atTop, 2*stepLog (i+1) ≤ exp (((2:ℝ)^i)/4) := by
  filter_upwards [stepTop.eventually (poly_room 10000 (2*2^10000))] with i hi
  rw [stepLog_pow,pow_succ' (2:ℝ) i,mul_pow,← mul_assoc]
  exact hi

lemma radius_top : Tendsto (fun i : ℕ => (stepR i:ℝ)) atTop atTop :=
  tendsto_atTop_mono stepR_left (tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp stepTop))

private lemma step_prepared : ∀ᶠ i : ℕ in atTop,(stepR i:ℝ)^20 ≤ exp (stepW i) := by
  filter_upwards [stepTop.eventually (poly_room 4 40),stepTop.eventually (eventually_ge_atTop 1)]
    with i hi hv
  refine (pow_le_pow_left₀ (by positivity) (stepR_right i) 20).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  apply le_trans _ (stepW_left i)
  apply le_trans _ (exp_le_exp.mpr (show ((2:ℝ)^i)/4 ≤ (2:ℝ)^i by linarith))
  linarith only [hi,one_le_pow₀ (n:=4) hv]

private lemma credit_rate (k : ℕ) : ∀ᶠ v : ℝ in atTop, 4*(2*v)^k*v ≤ exp v/2 := by
  filter_upwards [(tendsto_exp_div_pow_atTop (k+1)).eventually
    (eventually_ge_atTop (8*(2:ℝ)^k)),eventually_gt_atTop (0:ℝ)] with v h hv
  rw [le_div_iff₀ (by positivity),pow_succ] at h
  rw [mul_pow,le_div_iff₀ (by norm_num)]
  exact (le_of_eq (by ring)).trans h

lemma budget_late : ∀ᶠ i : ℕ in atTop, Sift.Budget ((2:ℝ)^i) (stepW i) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  filter_upwards [h.eventually (credit_rate 10000),h.eventually
    (eventually_ge_atTop (100:ℝ))] with i hi hv
  refine ⟨hv,stepW_left _,(stepW_right i).trans (exp_le_exp.mpr (by linarith)),?_⟩
  exact hi.trans (div_le_div_of_nonneg_right (stepW_left i) (by norm_num))
private lemma price_top : ∀ᶠ i : ℕ in atTop,
    (stepW i:ℝ)^32 ≤ exp (stepW i) ∧ 100 ≤ (stepW i:ℝ) := by
  obtain ⟨w₀,h⟩ := eventually_atTop.mp Seven.Aux.Gate.price_late
  filter_upwards [Seven.Aux.Sift.stepW_top.eventually (eventually_ge_atTop (w₀:ℝ))] with i hi
  exact h _ (Nat.cast_le.mp hi)

lemma step_bound (hv : 100000 ≤ (2:ℝ)^i) :
    (stepR i:ℝ)^40028 ≤ exp (sqrt (stepLog i)) := by
  let v := (2:ℝ)^i
  have hv' : 100000 ≤ v := hv
  have h₁ : 1 ≤ v := by linarith
  have hs : v^5 ≤ sqrt (stepLog i) := by
    rw [← sqrt_sq (show 0 ≤ v^5 by positivity),stepLog_pow]
    exact Real.sqrt_le_sqrt (le_trans (by rw [← pow_mul])
      (pow_le_pow_right₀ h₁ (by decide : 5*2 ≤ 10000)))
  refine (pow_le_pow_left₀ (by positivity) (stepR_right i) 40028).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  change 40028 * (v^4 + 1) ≤ _
  linarith only [hs,one_le_pow₀ (n:=4) h₁,
    mul_le_mul_of_nonneg_right hv' (show 0 ≤ v^4 by positivity)]

lemma step_room {R r : ℝ} (hr : 20000 ≤ r) (hR : 2*R ≤ r) :
    log 16 + (2*R+1)*r^2400 ≤ r^40028 := by
  have h₁ : 1 ≤ r := by linarith
  have h₂ : log 16 ≤ r^2400 :=
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)).trans
      ((by linarith : (16:ℝ)-1 ≤ r).trans (le_self_pow₀ h₁ (by decide)))
  have h₃ : 2*R+2 ≤ r^2 := by
    nlinarith only [hr,hR]
  calc
    _ ≤ (2*R+2)*r^2400 := by linarith only [h₂]
    _ ≤ r^2*r^2400 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h₁ (by decide)

structure PreStep (i : ℕ) : Prop where
  budget : Sift.Budget ((2:ℝ)^i) (stepW i)
  stage : 100 ≤ (stepW i:ℝ)
  price : (stepW i:ℝ)^32 ≤ exp (stepW i)
  rlo : 20000 ≤ (stepR i:ℝ)
  rcol : Seven.Window.collisionCost 20000 ≤ stepR i
  prod : (stepR i:ℝ)^20 ≤ exp (stepW i)
  comp : stepW i ≤ stepR i
  angle : ∀ a : ℝ, 1/(stepW i:ℝ) ≤ a →
    1/(stepR i:ℝ) ≤ a/4 ∧ 1 ≤ (a/4)^10*(stepR i:ℝ)
  card : 2*stepLog (i+1) ≤ stepR i
  bound : (stepR i:ℝ)^40028 ≤ exp (sqrt (stepLog i))

theorem preStep_late : ∀ᶠ i : ℕ in atTop, PreStep i := by
  filter_upwards [budget_late,price_top,step_prepared,next_budget,
    stepTop.eventually (eventually_ge_atTop 100000),
    radius_top.eventually (eventually_ge_atTop 20000),
    radius_top.eventually (eventually_ge_atTop (Seven.Window.collisionCost 20000))]
    with i hb hp hx hn hv hr hc
  have hw := budgets hb.large (stepW_left _) (stepW_right _) (stepR_left _)
  refine ⟨hb,hp.2,hp.1,hr,hc,hx,Nat.cast_le.mp hw.1,hw.2.2.1,?_,step_bound hv⟩
  refine hn.trans ((exp_le_exp.mpr ?_).trans (stepR_left i))
  have h₁ : 1 ≤ (2:ℝ)^i := by linarith only [hb.large]
  exact (div_le_self (by positivity) (by norm_num)).trans (le_self_pow₀ h₁ (by decide))

variable {L a : ℝ}

lemma PreStep.room (h : PreStep i) (hl : 1 ≤ L) (hi : stepLog i ≤ (log L)^2) :
    (stepR i:ℝ)^40028 ≤ L := by
  refine h.bound.trans ((exp_le_exp.mpr ?_).trans_eq (exp_log (by linarith : 0<L)))
  exact (sqrt_le_sqrt hi).trans_eq (sqrt_sq (log_nonneg hl))

private lemma fiber_numeric {r x C : ℝ} {k : ℕ} (hr : 2 ≤ r)
    (hc : C ≤ r) (hl : 1 ≤ L) (h₁ : r^(k+2) ≤ exp (sqrt x)) (h₂ : r^(k+2) ≤ L) :
    C*(exp (-sqrt x) + 1/L) ≤ 1/r^k := by
  have hr' : 0 < r := by linarith
  rw [exp_neg,← one_div]
  refine (mul_le_mul hc (add_le_add (one_div_le_one_div_of_le (by positivity) h₁)
    (one_div_le_one_div_of_le (by positivity) h₂)) (by positivity) hr'.le).trans ?_
  rw [pow_add,← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm (r^k)]
  exact mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hr'.le) (by positivity)

lemma PreStep.fiber (h : PreStep i) (hl : 1 ≤ L) (hi : stepLog i ≤ (log L)^2)
    {x C : ℝ} (hx : stepLog i ≤ x) (hc : C ≤ stepR i) :
    C*(exp (-sqrt x) + 1/L) ≤ 1/(stepR i:ℝ)^40026 := by
  let r := (stepR i:ℝ)
  have hr : 2 ≤ r := by unfold r; linarith only [h.rlo]
  exact fiber_numeric hr hc hl (h.bound.trans (exp_le_exp.mpr (sqrt_le_sqrt hx)))
    (h.room hl hi)

variable {J : Finset Label}

lemma step_log_top : Tendsto stepLog atTop atTop := Seven.Aux.stepLog_top

lemma step_card (hm : stepMass J ≤ (2:ℝ)^i / 2)
    (hp : ∀ P ∈ J, Prime P)
    (hu : ∀ P ∈ J, log (P.absNorm:ℝ) ≤ stepLog (i+1)) :
    (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1)) := by
  let s := stepLog (i+1)
  have hs : (2:ℝ)^i ≤ s := by
    apply le_trans _ (stepLog_mono (Nat.le_succ i))
    rw [stepLog_pow]
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  have hc : (J.card:ℝ) ≤ stepMass J * exp s := by
    rw [stepMass,sum_mul]
    conv_lhs => rw [← mul_one (J.card:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro P hP
    have hp' := Sieve.norm_pos (hp P hP)
    rw [one_div,← div_eq_inv_mul,one_le_div hp']
    exact (log_le_iff_le_exp hp').mp (hu P hP)
  rw [two_mul,exp_add]
  have he := add_one_le_exp s
  refine (add_le_add hc (one_le_exp (stepLog_pos (i+1)).le)).trans ?_
  change stepMass J * exp s + exp s ≤ exp s * exp s
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs,hm,he,pow_pos (show (0:ℝ)<2 by norm_num) i]) (exp_pos _).le

lemma PreStep.mass (h : PreStep i) (hm : stepMass J ≤ (2:ℝ)^i / 2)
    (hp : ∀ P ∈ J, Prime P) :
    stepMass J ≤ (stepW i:ℝ)^5 ∧ Sift.extra ((2:ℝ)^i) ≤ primeDensity J := by
  constructor
  · apply le_trans _ (le_self_pow₀ h.budget.size (by decide : 5 ≠ 0))
    linarith only [hm,h.budget.lo,add_one_le_exp ((2:ℝ)^i),h.budget.large]
  · have he := Sieve.density_lower_of_sum hp hm
    rw [mul_div_cancel₀ _ (by norm_num)] at he
    exact he

lemma PreStep.reach (h : PreStep i) (hl : 1 ≤ L) (hi : stepLog i ≤ (log L)^2)
    {R B : ℝ} (hB : 0 ≤ B) (hb : L*B ≤ R) :
    (stepR i:ℝ)^126 * B ≤ R := by
  exact (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by linarith only [h.rlo] : 1 ≤ (stepR i:ℝ))
      (by decide : 126 ≤ 40028)).trans (h.room hl hi)) hB).trans hb

lemma step_range {D : ℝ} (hD : 0 < D) :
    ∀ᶠ l₀ : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ a, 1/(log L)^400 / 10 ≤ a → a ≤ 1 → ∃ l u : ℕ, l₀ ≤ l ∧ l < u ∧
        1/(stepW l:ℝ) ≤ a ∧ D * stepLog u ≤ (log L)^2 ∧ stepLog u ≤ (log L)^2 ∧
        stepLog l ≤ C / sqrt (sqrt a) ∧ (log L)^2 ≤ C * stepLog u := by
  let D' := 100000*(D+1)
  have hD' : 1 ≤ D' := by unfold D'; linarith
  filter_upwards [Seven.Aux.pre_range hD'] with l₀ h
  obtain ⟨C,hC,h⟩ := h
  let E := max C (Seven.Aux.prePad D')
  have hE : 0 < E := hC.trans_le (le_max_left _ _)
  refine ⟨E,hE,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with L h hl a ha hu
  have ha' : Seven.ConeSelection.midCut L /10 ≤ a := by
    rw [Seven.ConeSelection.midCut,Seven.highWidth,← pow_mul,← one_div]
    exact ha
  obtain ⟨l,u,h₀,hlu,ha'',hb,_,_,hc,_,hd⟩ := h a ha' hu
  obtain ⟨_,hlo,hhi⟩ := Seven.Aux.highK_bounds hl
  rw [Seven.Aux.highStart] at hd
  rw [Seven.Aux.high_log] at hb hlo hhi hd
  have hpos := stepLog_pos u
  have hpay : (D+1)*stepLog u ≤ (log L)^2 := by
    change D' * stepLog u ≤ _ at hb
    unfold D' at hb
    nlinarith only [hb,mul_le_mul_of_nonneg_right hhi (by linarith : 0 ≤ log L),hl,sq_nonneg (log L)]
  refine ⟨l,u,h₀,hlu,ha'',by linarith only [hpay,hpos],?_,?_,?_⟩
  · exact (le_mul_of_one_le_left hpos.le (by linarith : 1 ≤ D+1)).trans hpay
  · exact hc.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
    refine le_trans ?_ hd
    nlinarith only [mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ log L),sq_nonneg (log L)]

end Quartic5.Mid

end
end

section

/-!
Selecting the pre-sieve rows from all norm-prime ideals except a bounded-cost set.
-/

open Finset Real Filter
open Seven.Aux (stepW stepR preBase preBase_one)
open Seven (oneDegreeBand mem_oneDegreeBand mertens_oneDegreeBand)
open scoped Classical
noncomputable section
namespace Quartic5.Mid
open Quartic5.Field

variable {D B C L a : ℝ} {i k l u b : ℕ}
variable {J E : Finset Label} {A : ℕ → Finset Label} {ν : ℕ → ℕ}

def strip (l u : ℕ) := oneDegreeBand K (stepLog l) (stepLog u / 2)

lemma strip_mem {P : Label} (h : P ∈ strip l u) :
    P.absNorm.Prime ∧ exp (stepLog l) < P.absNorm ∧
    (P.absNorm:ℝ) ≤ exp (stepLog u / 2) := (mem_oneDegreeBand K).mp h

lemma strip_log {P : Label} (h : P ∈ strip l u) :
    stepLog l ≤ log (P.absNorm:ℝ) ∧ log (P.absNorm:ℝ) < stepLog u := by
  have hp := Sieve.norm_pos (Sieve.band_prime h)
  have hh := strip_mem h
  exact ⟨(le_log_iff_exp_le hp).mpr hh.2.1.le,
    ((log_le_iff_le_exp hp).mpr hh.2.2).trans_lt (by linarith only [stepLog_pos u])⟩

lemma strip_gap (h : l < u) : stepLog l ≤ stepLog u / 2 := by
  linarith only [stepLog_pos l,stepLog_grow l,stepLog_mono (show l+1 ≤ u from h)]

lemma strip_mass_late :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i : ℕ in atTop, ∀ J : Finset Label,
      (∀ P ∈ J, P.absNorm.Prime) → stepMass (stepBand J i) ≤ B := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  have ht := step_log_top.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hp : 0 < log (2*preBase) := log_pos (by linarith only [preBase_one])
  refine ⟨C+log (2*preBase),by positivity,?_⟩
  filter_upwards [ht.eventually h] with i hi J hJ
  have he : stepLog (i+1) = preBase * stepLog i := pow_succ' preBase i
  have hi₁ : stepLog i/2 ≤ stepLog (i+1) := by
    linarith only [stepLog_pos i,stepLog_grow i]
  have h₁ : stepBand J i ⊆ oneDegreeBand K (stepLog i/2) (stepLog (i+1)) := by
    intro P hP
    obtain ⟨hP,hlo,hhi⟩ := stepBand_mem.mp hP
    have hpn := hJ P hP
    have hp' : 0 < (P.absNorm:ℝ) := by exact_mod_cast hpn.pos
    refine (mem_oneDegreeBand K).mpr ⟨hpn,(lt_log_iff_exp_lt hp').mp ?_,
      (log_le_iff_le_exp hp').mp hhi.le⟩
    linarith only [hlo,stepLog_pos i]
  refine (stepMass_mono h₁).trans ?_
  have hu := (abs_le.mp (hi _ hi₁)).2
  have he' : stepLog (i+1) / (stepLog i/2) = 2*preBase := by
    rw [he]
    have hh := stepLog_pos i
    field_simp
  rw [he'] at hu
  unfold stepMass
  linarith only [hu]

lemma strip_prefix_late :
    ∀ᶠ l : ℕ in atTop, ∀ i ≥ l, ∀ J : Finset Label,
      J ⊆ oneDegreeBand K (stepLog l) (stepLog (i+1)) →
      stepMass J ≤ (2:ℝ)^i / 2 := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp
    (next_budget.and (stepTop.eventually (eventually_ge_atTop (4*C))))
  filter_upwards [eventually_ge_atTop i₀,step_log_top.eventually h,
    step_log_top.eventually (eventually_ge_atTop 1)] with l hl hm hl₁ i hi J hJ
  obtain ⟨h₁,h₂⟩ := hi₀ i (hl.trans hi)
  refine (stepMass_mono hJ).trans ?_
  have h₃ := (abs_le.mp (hm (stepLog (i+1)) (stepLog_mono (by omega)))).2
  have h₄ : log (stepLog (i+1)/stepLog l) ≤ (2:ℝ)^i /4 := by
    have hp := stepLog_pos (i+1)
    have hp' := stepLog_pos l
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((div_le_self hp.le hl₁).trans (by linarith only [h₁,hp]))
  unfold stepMass
  linarith only [h₂,h₃,h₄]

lemma strip_prefix (h : J ⊆ strip l u) {I : Finset Label} (hI : I ⊆ J)
    (hu : ∀ P ∈ I, log (P.absNorm:ℝ) ≤ stepLog (i+1)) :
    I ⊆ oneDegreeBand K (stepLog l) (stepLog (i+1)) := by
  intro P hP
  have hx := h (hI hP)
  obtain ⟨hpn,hlo,_⟩ := strip_mem hx
  exact (mem_oneDegreeBand K).mpr
    ⟨hpn,hlo,(log_le_iff_le_exp (Sieve.norm_pos (Sieve.band_prime hx))).mp (hu P hP)⟩

lemma strip_pack :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ l : ℕ in atTop, ∀ u ≥ l, ∀ J : Finset Label, J ⊆ strip l u →
      ∃ (k : ℕ) (A : ℕ → Finset Label) (ν : ℕ → ℕ), Sift.seen A k = J ∧ Rows A ν k l u D := by
  obtain ⟨B,hB,h⟩ := strip_mass_late
  obtain ⟨D,hD,hd⟩ := step_pack hB
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp h
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop i₀,hd] with l hl hpack u hu J hJ
  obtain ⟨k,A,ν,hall,hdis,hmon,hvalid,hsq,hpay⟩ := hpack u hu J
    (fun P hP => strip_log (hJ hP))
    (fun i hi => hi₀ i (hl.trans (mem_Ico.mp hi).1) J
      (fun P hP => (strip_mem (hJ hP)).1))
  have hseen : Sift.seen A k = J := hall
  exact ⟨k,A,ν,hseen,⟨hdis,hmon,by rw [hseen];exact hvalid,hsq,hpay⟩⟩

lemma strip_density :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ l : ℕ in atTop, ∀ u > l, ∀ E : Finset Label,
      primeDensity (strip l u \ E) ≤ exp (B+stepMass E) * (stepLog l / (stepLog u /2)) := by
  obtain ⟨B,hB,h⟩ := Sieve.band_survival
  refine ⟨B,hB,?_⟩
  filter_upwards [step_log_top.eventually h] with l hl u hu E
  have hs : strip l u \ (strip l u \ E) ⊆ E := by
    intro P hP
    by_contra hc
    exact (mem_sdiff.mp hP).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hP).1,hc⟩)
  exact (hl _ (strip_gap hu) (stepMass E) (strip l u \ E)
    sdiff_subset (stepMass_mono hs)).2


private lemma strip_discount {R r x d Z W : ℝ}
    (hR : 0 < R) (hd : 0 ≤ d) (hW : 0 < W)
    (hx' : x ≤ W*R) (hd' : d ≤ Z * (r/(R/2))) (hZ : 0 ≤ Z)
    (ha : r ≤ W/a) :
    x*d ≤ (2*W^2*Z)/a := by
  calc
    _ ≤ W*R*(Z*(r/(R/2))) := mul_le_mul hx' hd' hd (by positivity)
    _ = (2*W*Z)*r := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*W*Z by positivity)).trans_eq (by ring)

structure Bands (L a D C W : ℝ) (E : Finset Label) (k l u : ℕ)
    (A : ℕ → Finset Label) (ν : ℕ → ℕ) : Prop where
  rows : Rows A ν k l u D
  valid : ∀ P ∈ Sift.seen A k, P ∉ E ∧ Prime P ∧ P.absNorm.Prime ∧
    (P.absNorm:ℝ) ≤ exp L
  item : ∀ b < k, PreStep (ν b) ∧ C ≤ stepR (ν b) ∧ stepLog (ν b) ≤ (log L)^2 ∧
    1/(stepW (ν b):ℝ) ≤ a ∧ stepMass (Sift.seen A (b+1)) ≤ (2:ℝ)^(ν b)/2
  budget : D * stepLog u ≤ (log L)^2
  discount : (log L)^2 * primeDensity (Sift.seen A k) ≤ W / sqrt (sqrt a)

lemma log_square : ∀ᶠ L : ℝ in atTop, (log L)^2 ≤ L := by
  filter_upwards [tendsto_log_atTop.eventually ((tendsto_exp_div_pow_atTop 2).eventually
      (eventually_ge_atTop 1)),tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℝ)] with L h hl hL
  rwa [exp_log hL,one_le_div (by positivity)] at h

set_option maxHeartbeats 700000 in
theorem bands_late (B C : ℝ) :
    ∃ D W : ℝ, 0 < D ∧ 0 < W ∧ ∀ᶠ L : ℝ in atTop,
      ∀ E : Finset Label, stepMass E ≤ B →
      ∀ a : ℝ, 1/(log L)^400/10 ≤ a → a ≤ 1 →
      ∃ (k l u : ℕ) (A : ℕ → Finset Label) (ν : ℕ → ℕ), Bands L a D C W E k l u A ν := by
  obtain ⟨D,hD,hpack⟩ := strip_pack
  obtain ⟨F,hF,hdens⟩ := strip_density
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp
    (hpack.and (hdens.and (strip_prefix_late.and
      (preStep_late.and (radius_top.eventually (eventually_ge_atTop C))))))
  obtain ⟨l₀,h₀,W,hW,hr⟩ := ((eventually_ge_atTop i₀).and (step_range hD)).exists
  refine ⟨D,2*W^2*exp (F+B),hD,by positivity,?_⟩
  filter_upwards [hr,log_square] with L hrange hlog E hE a ha hu
  obtain ⟨l,u,hl,hlu,hw,hbudget,htop,hlo,hhi⟩ := hrange a ha hu
  let J := strip l u \ E
  have hj : J ⊆ strip l u := sdiff_subset
  have hp : ∀ P ∈ J, Prime P := fun _ hP => Sieve.band_prime (hj hP)
  obtain ⟨hpack',hdens',hprefix,_⟩ := hi₀ l (h₀.trans hl)
  obtain ⟨k,A,ν,hseen,hrows⟩ := hpack' u hlu.le J hj
  refine ⟨k,l,u,A,ν,hrows,?_,?_,hbudget,?_⟩
  · rw [hseen]
    intro P hP
    have hh := hj hP
    exact ⟨(mem_sdiff.mp hP).2,hp P hP,(strip_mem hh).1,
      (log_le_iff_le_exp (Sieve.norm_pos (hp P hP))).mp
        ((strip_log hh).2.le.trans (htop.trans hlog))⟩
  · intro b hb
    obtain ⟨hl',hu'⟩ := mem_Ico.mp (hrows.valid b hb).1
    obtain ⟨_,_,_,hstep,hC⟩ := hi₀ (ν b) (h₀.trans (hl.trans hl'))
    refine ⟨hstep,hC,(stepLog_mono hu'.le).trans htop,
      (Seven.Aux.Sift.stepW_compare hl').trans hw,hprefix (ν b) hl' _ ?_⟩
    exact strip_prefix (by rw [hseen]; exact hj) (prefix_sub hb) (hrows.high hb)
  · rw [hseen]
    refine strip_discount (stepLog_pos u)
      (primeDensity_pos hp).le hW hhi ?_ (exp_pos _).le hlo
    exact (hdens' u hlu E).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith only [hE]))
      (div_nonneg (stepLog_pos l).le (by linarith only [stepLog_pos u])))

end Quartic5.Mid

end
end

section

/-!
From the scalar estimates on each pre-sieve layer to a bound at one threshold.
-/

open Finset Real Filter
open Seven.Aux (stepW stepR stepW_left stepR_left)
open Seven.Window (prob)
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Mid
open Quartic5.Field Edge

structure Inputs {I : Type} [Fintype I] (T N : ℕ) [NeZero N] (L B C p Q : ℝ)
    (E : Finset Label) (s : I → Quad) (f : Grid N → ℂ) : Prop where
  tall : 0 < (T:ℝ)
  grid : 6*T < N
  moduli : T.factorial ∣ N
  scale : L = log T
  large : 1 ≤ L
  radius : 0 ≤ B
  small : ∀ i, ‖s i‖ ≤ B
  reach : L*B ≤ T
  density : 0 < p
  mass : 0 ≤ Q
  size : ((centers N (3*T)).card:ℝ) ≤ Q/p^2
  second : (∑ x, ‖shifted (reduce N) s f x‖^2) ≤ Q
  fourth : (∑ x, ‖shifted (reduce N) s f x‖^4) ≤ Q * p^2
  support : ∀ x ∉ centers N (3*T), ∀ y : Quad, ‖y‖ ≤ 2*T → f (x+reduce N y) = 0
  avoid : ∀ P ∉ E, Prime P → P.absNorm.Prime → P.absNorm ≤ T →
    ∀ x, f x ≠ 0 → gridMap N P x ≠ 0
  spread : ∀ P ∉ E, Prime P → P.absNorm.Prime → P.absNorm ≤ T →
    ∀ b, prob (fun i => localMap P (s i) = b) ≤
      C*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/L)

variable {T N : ℕ} [NeZero N] {I : Type} [Fintype I]
    {L B C p Q a D W : ℝ} {E : Finset Label} {s : I → Quad} {f : Grid N → ℂ}
    {k l u b : ℕ} {A : ℕ → Finset Label} {ν : ℕ → ℕ}

lemma Inputs.up (h : Inputs T N L B C p Q E s f) {R : ℝ} (hr : Q ≤ R) :
    Inputs T N L B C p R E s f := by
  exact {h with
    mass := h.mass.trans hr
    size := h.size.trans (div_le_div_of_nonneg_right hr (sq_nonneg _))
    second := h.second.trans hr
    fourth := h.fourth.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))}

lemma Inputs.primes (h : Inputs T N L B C p Q E s f) (j : Bands L a D C W E k l u A ν)
    (P : Label) (hP : P ∈ Sift.seen A k) :
    P ∉ E ∧ Prime P ∧ P.absNorm.Prime ∧ P.absNorm ≤ T := by
  obtain ⟨he,hp,hn,ht⟩ := j.valid _ hP
  rw [h.scale,exp_log h.tall] at ht
  exact ⟨he,hp,hn,Nat.cast_le.mp ht⟩

lemma Inputs.crt (h : Inputs T N L B C p Q E s f) (j : Bands L a D C W E k l u A ν)
    (hb : b < k) :
    CRT (gridMap N) (centers N (3*T)) (Sift.seen A (b+1)) (stepR (ν b)) := by
  obtain ⟨g,_,hi,_⟩ := j.item b hb
  have hn : 2*(3*T) < N := by linarith only [h.grid]
  refine grid_crt hn h.moduli ?_ (stepLog_pos (ν b+1)).le ?_
  · intro P hP
    obtain ⟨_,hp,_,ht⟩ := h.primes j P (prefix_sub hb hP)
    exact ⟨hp,ht,(log_le_iff_le_exp (Sieve.norm_pos hp)).mp (j.rows.high hb P hP)⟩
  refine ((step_room g.rlo g.card).trans (g.room h.large hi)).trans ?_
  rw [h.scale]
  exact log_le_log h.tall (by push_cast; linarith only [h.tall])

lemma Inputs.flat (h : Inputs T N L B C p Q E s f) (j : Bands L a D C W E k l u A ν)
    (hb : b < k) (P : Label) (hP : P ∈ A b) (t : LocalField P) :
    prob (fun i => gridMap N P (reduce N (s i)) = t) ≤ 1/(stepR (ν b):ℝ)^40026 := by
  obtain ⟨g,hc,hi,_⟩ := j.item b hb
  obtain ⟨hP',hp,hn,ht⟩ := h.primes j P (Sift.seen_sub A hb hP)
  have hx := (stepBand_mem.mp ((j.rows.valid b hb).2.2.2 hP)).2.1
  simp_rw [gridMap_small h.moduli hp ht]
  exact (h.spread P hP' hp hn ht t).trans (g.fiber h.large hi hx hc)

variable [Nonempty I]

set_option maxHeartbeats 800000 in
lemma Inputs.layer (h : Inputs T N L B C p Q E s f) (j : Bands L a D C W E k l u A ν)
    (hu : a ≤ 1) (he : energy (reduce N) s f a ≤ Q) (hb : b < k) :
    Sift.Input (pattern (gridMap N)) A b (power (reduce N) s f a)
      ((2:ℝ)^(ν b)) (stepW (ν b)) Q := by
  obtain ⟨g,_,hi,hw,hm⟩ := j.item b hb
  have hr := g.reach h.large hi h.radius h.reach
  have hry := ready (reduce N) s f h.radius h.small hr g.stage g.comp g.price hw hu h.density h.mass
    h.support he h.second h.fourth
  have hp : ∀ P ∈ Sift.seen A (b+1), Prime P :=
    fun P hP => (j.valid P (prefix_sub hb hP)).2.1
  obtain ⟨hm',hρ⟩ := g.mass hm hp
  obtain ⟨_,hb',hprice,_⟩ := j.rows.valid b hb
  have hc := step_card hm hp (j.rows.high hb)
  have hc' : ((A b).card:ℝ) ≤ exp (stepR (ν b)) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr
      (card_le_card (Sift.seen_sub A (Nat.lt_succ_self b)))
    exact (hh.trans (by linarith only [hc])).trans (exp_le_exp.mpr g.card)
  rw [stepLog_pow,pow_succ' (2:ℝ) (ν b)] at hc
  exact hry.input (q:=gridMap N) (A:=A) (k:=b) (r:=stepR (ν b))
    Subset.rfl (Sift.seen_disjoint A j.rows.disjoint hb)
    hprice (by exact_mod_cast hb') g.budget hρ hc g.rlo g.rcol (g.angle a hw).1
    (g.angle a hw).2 hc' (h.flat j hb) h.radius h.small hr
    (centers_nonempty _ _) h.size (fun P hP => field_card (hp P hP))
    hp hm' (h.crt j hb) g.comp g.prod (stepR_left _)

lemma Inputs.collect (h : Inputs T N L B C p Q E s f) (j : Bands L a D C W E k l u A ν)
    (ha : 0 < a) (hu : a ≤ 1) {Y : ℝ}
    (hw : Wide (reduce N) s f a ((log L)^2) Y) (hy : 0 ≤ Y) :
    energy (reduce N) s f a ^ 2 ≤ Y * (primeDensity (Sift.seen A k) * exp (1+4*D) *
      (2*(energy (reduce N) s f a+Q))) := by
  have he := energy_nonneg (reduce N) s f ha hu
  have h' := h.up (le_add_of_nonneg_left he)
  have ht := le_add_of_nonneg_right (a:=energy (reduce N) s f a) h.mass
  have hp : ∀ P ∈ Sift.seen A k, Prime P := fun P hP => (j.valid P hP).2.1
  refine j.rows.energy (q:=gridMap N) ha hu hp (fun P hP => field_card (hp P hP))
    ?_ h'.mass ht (fun b hb => h'.layer j hu ht hb) j.budget hw hy
  intro P hP
  obtain ⟨he',hp',hn',ht'⟩ := h.primes j P hP
  exact h.avoid P he' hp' hn' ht'

open Seven.Aux (fourthRoot fourthRoot_pos fourthRoot_pow)

private lemma collect_numeric {x y H ρ Z F : ℝ}
    (hQ : 0 ≤ Q) (hW : 0 < W) (hZ : 0 < Z) (hF : 0 < F)
    (ha : 0 < a) (hu : a ≤ 1) (hx : 0 ≤ x) (hy : y ≤ 2*x)
    (hρ : H*ρ ≤ W / fourthRoot a)
    (hs : x^2 ≤ (Z*H/sqrt a*Q) * (ρ*F*(2*(x+Q)))) :
    a*y ≤ (2+8*Z*W*F) * Q * fourthRoot a := by
  have he := fourthRoot_pos ha
  have hl : fourthRoot a ≤ 1 := sqrt_le_one.mpr (sqrt_le_one.mpr hu)
  have he₂ : fourthRoot a ^ 2 = sqrt a := sq_sqrt (sqrt_nonneg _)
  have he₄ := fourthRoot_pow ha.le
  have hc : x * fourthRoot a ^ 3 ≤ (1+4*Z*W*F)*Q := by
    rcases le_or_gt x Q with h|h
    · exact (mul_le_of_le_one_right hx (pow_le_one₀ he.le hl)).trans
        (h.trans (le_mul_of_one_le_left hQ (by linarith only [show 0 ≤ 4*Z*W*F by positivity])))
    have h₁ : 0 < x := hQ.trans_lt h
    have hb : x^2 * fourthRoot a ^ 3 ≤ (H*ρ * fourthRoot a)*(Z*F*Q*(2*(x+Q))) := by
      refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
      rw [← he₂]
      field_simp
    have h₂ := (le_div_iff₀ he).mp hρ
    apply le_of_mul_le_mul_left _ h₁
    calc
      _ = x^2 * fourthRoot a ^ 3 := by ring
      _ ≤ W*(Z*F*Q*(2*(x+Q))) := hb.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
      _ ≤ W*(Z*F*Q*(2*(x+x))) := by gcongr
      _ ≤ _ := by linarith only [mul_nonneg hx hQ]
  calc
    _ ≤ a*(2*x) := mul_le_mul_of_nonneg_left hy ha.le
    _ = 2 * (x * fourthRoot a ^ 3) * fourthRoot a := by
      conv_lhs => rw [← he₄]
      ring
    _ ≤ 2 * ((1+4*Z*W*F)*Q) * fourthRoot a := by gcongr
    _ = _ := by ring

def threshold (N : ℕ) [NeZero N] (s : I → Quad) (f : Grid N → ℂ) (a : ℝ) :=
   𝔼 ξ, if a ≤ size (reduce N) s ξ then ‖Seven.fiberFourier f ξ‖^2 else 0

theorem Inputs.threshold_le (h : Inputs T N L B C p Q E s f) (j : Bands L a D C W E k l u A ν)
    (ha : 0 < a) (hu : a ≤ 1) (hW : 0 < W) {Z : ℝ} (hZ : 0 < Z)
    (hw : Wide (reduce N) s f a ((log L)^2) (Z*(log L)^2/sqrt a*Q)) :
    a * threshold N s f a ≤ (2+8*Z*W*exp (1+4*D)) * Q * fourthRoot a :=
  collect_numeric h.mass hW hZ (exp_pos _) ha hu
    (energy_nonneg (reduce N) s f ha hu)
    (energy_cover (reduce N) s f ha hu) j.discount
    (h.collect j ha hu hw (by have := h.mass; positivity))

theorem threshold_late (B C : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ a : ℝ, 1/(log L)^400/10 ≤ a → a ≤ 1 →
      ∀ {I : Type} [Fintype I] [Nonempty I] {T N : ℕ} [NeZero N]
          {R p Q : ℝ} {s : I → Quad} {f : Grid N → ℂ},
        Inputs T N L R C p Q E s f →
        Wide (reduce N) s f a ((log L)^2) (Z*(log L)^2/sqrt a*Q) →
        a * threshold N s f a ≤ X * Q * fourthRoot a := by
  obtain ⟨D,W,_,hW,h⟩ := bands_late B C
  refine ⟨2+8*Z*W*exp (1+4*D),by positivity,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with L hL hl E hE a ha hu I _ _ T N _ R p Q s f hI hw
  obtain ⟨k,l,u,A,ν,hj⟩ := hL E hE a ha hu
  exact hI.threshold_le hj (lt_of_lt_of_le (by positivity) ha) hu hW hZ hw

end Quartic5.Mid

end
end

section

/-!
Concrete torus indicators, the real symbol of a symmetric set of units,
and the physical moment estimates needed by the pre-sieve.
-/

open Finset Filter
open Real (log exp sqrt exp_pos)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Mid
open Quartic5.Field Supply Edge

variable {T N : ℕ} {z : Quad} {P U : Finset Quad} {x : Quad}

def moveBy (z : Quad) (U : Finset Quad) (u : U) : Quad := prod u.val z
def shape (z : Quad) (U : Finset Quad) : Finset Quad := U.image (fun u => prod u z)
def mask (P : Finset Quad) (x : Quad) : ℝ := if x ∈ P then 1 else 0
def flag (N : ℕ) (P : Finset Quad) (x : Grid N) : ℂ :=
  if x ∈ P.image (reduce N) then 1 else 0

lemma prod_injective (hz : z ≠ 0) : Function.Injective (fun u => prod u z) := by
  intro x y he
  change prod x z = prod y z at he
  have hz' : ofQuad z ≠ 0 := by
    exact fun h => hz (ofQuad_inj (by rw [h,map_zero]))
  exact ofQuad_inj (mul_right_cancel₀ hz' (by rw [← ofQuad_mul,← ofQuad_mul,he]))

lemma prod_negative (u z : Quad) : prod (-u) z = -prod u z := by
  apply ofQuad_inj
  rw [ofQuad_mul,map_neg,map_neg,ofQuad_mul,neg_mul]

lemma attach_avg {α K : Type} [RCLike K] (U : Finset α) (f : α → K) :
    (𝔼 u : U, f u.val) = 𝔼 u ∈ U, f u := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,Fintype.card_coe,
    ← sum_attach U f,attach_eq_univ]

lemma shape_avg (hz : z ≠ 0) (U : Finset Quad) (f : Quad → ℝ) :
    (𝔼 u : U, f (moveBy z U u)) = 𝔼 y ∈ shape z U, f y := by
  rw [shape,expect_eq_sum_div_card (s:=U.image _),sum_image (prod_injective hz).injOn,
    card_image_of_injective _ (prod_injective hz)]
  exact (attach_avg U (fun u => f (prod u z))).trans (expect_eq_sum_div_card _ _)

def Symmetric (U : Finset Quad) := ∀ u ∈ U, -u ∈ U

lemma symbol_size [NeZero N] (hs : Symmetric U) (z : Quad) (ξ : Freq N) :
    size (reduce N) (moveBy z U) ξ = |symbol z U ξ| := by
  let t := fun u : U => ξ (reduce N (prod u.val z))
  let σ : U ≃ U :=
    { toFun := fun u => ⟨-u.val,hs _ u.property⟩
      invFun := fun u => ⟨-u.val,hs _ u.property⟩
      left_inv := fun u => Subtype.ext (neg_neg _)
      right_inv := fun u => Subtype.ext (neg_neg _) }
  have he : conj (𝔼 u, t u) = 𝔼 u, t u := by
    rw [map_expect]
    apply Fintype.expect_equiv σ
    intro u
    change conj (ξ (reduce N (prod u.val z))) = ξ (reduce N (prod (-u.val) z))
    rw [prod_negative,map_neg,AddChar.map_neg_eq_conj]
  have hr : (𝔼 u, t u) = (symbol z U ξ : ℂ) := by
    rw [symbol,← Complex.re_expect,← attach_avg U]
    change (𝔼 u, t u) = ((𝔼 u, t u).re : ℂ)
    exact (Complex.conj_eq_iff_re.mp he).symm
  change ‖𝔼 u, t u‖ = _
  rw [hr,Complex.norm_real,Real.norm_eq_abs]

lemma prime_sub (T : ℕ) : thinBox T ⊆ box4 T :=
  fun _ hx => box_mem.mpr (thinBox_mem hx).1

lemma flag_support (hP : P ⊆ box4 T) (x : Grid N) (hx : x ∉ centers N (3*T))
    (y : Quad) (hy : ‖y‖ ≤ 2*T) :
    flag N P (x+reduce N y) = 0 := by
  rw [flag]
  refine ite_eq_right ?_
  intro he
  obtain ⟨v,hv,hev⟩ := mem_image.mp he
  refine hx (mem_image.mpr ⟨v-y,box_mem.mpr ?_,?_⟩)
  · push_cast
    exact (norm_sub_le _ _).trans (by linarith only [hy,box_mem.mp (hP hv)])
  rw [map_sub,hev,add_sub_cancel_right]

lemma flag_reduce (hN : 6*T < N) (hP : P ⊆ box4 T) (hx : ‖x‖ ≤ 3*T) :
    flag N P (reduce N x) = (mask P x:ℂ) := by
  have he : reduce N x ∈ P.image (reduce N) ↔ x ∈ P := by
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    have h₁ : x ∈ box4 ((3*T:ℕ):ℝ) := box_mem.mpr (by push_cast; exact hx)
    have h₂ : v ∈ box4 ((3*T:ℕ):ℝ) := box_mem.mpr (by
      push_cast
      linarith only [box_mem.mp (hP hv),norm_nonneg v])
    rwa [grid_inj (by omega : 2*(3*T)<N) h₂ h₁ he] at hv
  by_cases hx' : x ∈ P <;> simp [flag,mask,he,hx']

variable [NeZero N]

lemma flag_fourier (hN : 6*T < N) (hP : P ⊆ box4 T) (ξ : Freq N) :
    Seven.fiberFourier (flag N P) ξ = wave P ξ := by
  have hi : Set.InjOn (reduce N) (P : Set Quad) :=
    (grid_inj (by omega : 2*T < N)).mono hP
  simp only [Seven.fiberFourier,flag,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_image hi]
  rfl

omit [NeZero N] in
lemma flag_shift_zero (hP : P ⊆ box4 T) (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T)
    (x : Grid N) (hx : x ∉ centers N (2*T)) :
    shifted (reduce N) (moveBy z U) (flag N P) x = 0 := by
  refine expect_eq_zero fun u _ => ?_
  rw [flag]
  refine ite_eq_right ?_
  intro he
  obtain ⟨v,hv,hev⟩ := mem_image.mp he
  refine hx (mem_image.mpr ⟨v+moveBy z U u,box_mem.mpr ?_,?_⟩)
  · push_cast
    exact (norm_add_le _ _).trans (by linarith only [hs u,box_mem.mp (hP hv)])
  rw [map_add,hev,sub_add_cancel]

omit [NeZero N] in
lemma flag_shift (hN : 6*T < N) (hP : P ⊆ box4 T) (hz : z ≠ 0)
    (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T) (hx : ‖x‖ ≤ 2*T) :
    ‖shifted (reduce N) (moveBy z U) (flag N P) (reduce N x)‖ =
       𝔼 y ∈ shape z U, mask P (x-y) := by
  have he : shifted (reduce N) (moveBy z U) (flag N P) (reduce N x) =
      ((𝔼 y ∈ shape z U, mask P (x-y) : ℝ) : ℂ) := by
    rw [shifted,← shape_avg hz U (fun y => mask P (x-y)),Complex.ofReal_expect]
    refine expect_congr rfl fun u _ => ?_
    rw [← map_sub,flag_reduce hN hP ((norm_sub_le _ _).trans (by linarith only [hx,hs u]))]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  refine expect_nonneg fun y _ => ?_
  unfold mask
  split <;> norm_num

lemma shifted_restrict (hP : P ⊆ box4 T) (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T)
    {k : ℕ} (hk : k ≠ 0) :
    (∑ x, ‖shifted (reduce N) (moveBy z U) (flag N P) x‖^k) =
      ∑ x ∈ centers N (2*T), ‖shifted (reduce N) (moveBy z U) (flag N P) x‖^k := by
  symm
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  rw [flag_shift_zero hP hs x hx,norm_zero,zero_pow hk]

lemma fourth_eq (hN : 6*T < N) (hP : P ⊆ box4 T) (hz : z ≠ 0)
    (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T) :
    (∑ x, ‖shifted (reduce N) (moveBy z U) (flag N P) x‖^4) =
      ∑ x ∈ box4 ((2*T:ℕ):ℝ), (𝔼 y ∈ shape z U, mask P (x-y))^4 := by
  rw [shifted_restrict hP hs (by decide),centers,sum_image (grid_inj (by omega : 2*(2*T)<N))]
  refine sum_congr rfl fun x hx => ?_
  rw [flag_shift hN hP hz hs (by simpa only [box_mem,Nat.cast_mul,Nat.cast_ofNat] using hx)]

lemma second_of_fourth (f : Grid N → ℂ) {M p : ℝ} (hM : 0 ≤ M) (hp : 0 < p)
    (hh : ((centers N (2*T)).card:ℝ) ≤ M/p^2)
    (hs : ∀ x ∉ centers N (2*T), f x = 0)
    (hf : (∑ x, ‖f x‖^4) ≤ M * p^2) :
    ∑ x, ‖f x‖^2 ≤ M := by
  have he : (∑ x, ‖f x‖^2) = ∑ x ∈ centers N (2*T), ‖f x‖^2 := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [hs x hx,norm_zero,zero_pow (by decide)]
  rw [he]
  apply le_of_sq_le_sq _ hM
  have h₁ := sum_mul_sq_le_sq_mul_sq (centers N (2*T)) (fun _ => (1:ℝ)) (fun x => ‖f x‖^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    show ∀ x : ℝ, (x^2)^2=x^4 by intro x;ring] at h₁
  have h₂ := (sum_le_sum_of_subset_of_nonneg (subset_univ (centers N (2*T)))
    (f:=fun x => ‖f x‖^4) (fun _ _ _ => by positivity)).trans hf
  refine h₁.trans ((mul_le_mul hh h₂ (by positivity) (by positivity)).trans_eq ?_)
  field_simp

lemma prime_avoid (hn : T.factorial ∣ N) {P : Label} (hp : Prime P)
    (ht : P.absNorm ≤ T) (x : Grid N) (hx : flag N (thinBox T) x ≠ 0) :
    gridMap N P x ≠ 0 := by
  have hh : x ∈ (thinBox T).image (reduce N) := by
    by_contra hc
    exact hx (by rw [flag,ite_eq_right hc])
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
  rw [gridMap_small hn hp ht]
  obtain ⟨_,hg,hh⟩ := thinBox_mem hv
  exact localMap_ne hp v hg (ht.trans_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt hh))

def mass (T : ℕ) : ℝ := (2*(T:ℝ)+1)^4 / log T ^ 2

lemma mass_pos (hL : 1 ≤ log T) : 0 < mass T := by
  have h : 0 < log T := by linarith
  unfold mass
  positivity

omit [NeZero N] in
lemma volume (hN : 6*T < N) (hL : 1 ≤ log T) {D : ℝ} (hD : 81 ≤ D)
    {R : ℕ} (hR : R ≤ 3*T) :
    ((centers N R).card:ℝ) ≤ D * mass T/(1/log T)^2 := by
  have hl : 0 < log T := by linarith
  have h : (R:ℝ) ≤ 3*T := by exact_mod_cast hR
  have he : D * mass T/(1/log T)^2 = D * (2*(T:ℝ)+1)^4 := by
    rw [mass]
    field_simp
  rw [he,centers_card (by omega)]
  calc
    _ ≤ (3*(2*(T:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num;exact hD) (by positivity)

set_option maxHeartbeats 500000 in
theorem inputs (hN : 6*T < N) (hn : T.factorial ∣ N)
    (hT : 1 < T) (hL : 1 ≤ log T)
    (hz : z ≠ 0) {C D : ℝ} (hD : 81 ≤ D) {E : Finset Label}
    (hs : ∀ u : U, ‖moveBy z U u‖ ≤ T / log T)
    (h4 : (∑ x ∈ box4 ((2*T:ℕ):ℝ), (𝔼 y ∈ shape z U, mask (thinBox T) (x-y))^4) ≤
      D * mass T * (1/log T)^2)
    (hf : ∀ P ∉ E, Prime P → P.absNorm.Prime → P.absNorm ≤ T →
      ∀ b, Seven.Window.prob (fun i => localMap P (moveBy z U i) = b) ≤
        C*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/log T)) :
    Inputs T N (log T) (T/log T) C (1/log T) (D * mass T) E
      (moveBy z U) (flag N (thinBox T)) := by
  have hl : 0 < log T := by linarith
  have hm := mass_pos hL
  have hD' : 0 < D := by linarith
  have hs' (u : U) := (hs u).trans (div_le_self (by positivity) hL)
  rw [← fourth_eq hN (prime_sub T) hz hs'] at h4
  refine ⟨by exact_mod_cast (show 0 < T by omega),hN,hn,rfl,hL,by positivity,hs,
    by rw [mul_div_cancel₀ _ hl.ne'],by positivity,by positivity,
    volume hN hL hD le_rfl,?_,h4,flag_support (prime_sub T),?_,hf⟩
  · exact second_of_fourth _ (by positivity) (by positivity)
      (volume hN hL hD (by omega)) (flag_shift_zero (prime_sub T) hs') h4
  exact fun _ _ hp _ ht => prime_avoid hn hp ht

def region (P : Finset Quad) (F : Freq N → Prop) :=
  𝔼 ξ : Freq N, if F ξ then ‖wave P ξ‖^2 else 0

def tail (N : ℕ) [NeZero N] (P U : Finset Quad) (z : Quad) (a : ℝ) :=
  region P (fun ξ : Freq N => a ≤ |symbol z U ξ|)

def WaveWide (N : ℕ) [NeZero N] (P U : Finset Quad) (z : Quad) (a H Y : ℝ) : Prop :=
  ∀ W : Finset (Freq N), (W.card:ℝ) ≤ exp H →
    region P (fun ξ => ∃ χ ∈ W, a/2 ≤ |symbol z U (ξ-χ)|) ≤ Y

lemma threshold_eq (hN : 6*T < N) (hP : P ⊆ box4 T) (hs : Symmetric U)
    (z : Quad) (a : ℝ) :
    threshold N (moveBy z U) (flag N P) a = tail N P U z a := by
  simp only [threshold,tail,region,symbol_size hs,flag_fourier hN hP]

lemma WaveWide.wide (hN : 6*T < N) (hP : P ⊆ box4 T) (hs : Symmetric U)
    {a H Y : ℝ} (h : WaveWide N P U z a H Y) :
    Wide (reduce N) (moveBy z U) (flag N P) a H Y := by
  intro W hw
  simp only [Seven.fiberWeight,mem_filter,mem_univ,true_and,symbol_size hs,flag_fourier hN hP]
  refine (le_of_eq ?_).trans (h W hw)
  refine expect_congr rfl fun ξ _ => ?_
  split_ifs <;> rfl

open Seven.Aux (fourthRoot)

theorem threshold_wave_late (B C : ℝ) {D Z : ℝ} (hD : 81 ≤ D) (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      ∀ (U : Finset Quad), U.Nonempty → Symmetric U →
      ∀ z : Quad, z ≠ 0 →
      (∀ u : U, ‖moveBy z U u‖ ≤ T / log T) →
      (∑ x ∈ box4 ((2*T:ℕ):ℝ), (𝔼 y ∈ shape z U, mask (thinBox T) (x-y))^4) ≤
        D * mass T * (1/log T)^2 →
      (∀ P ∉ E, Prime P → P.absNorm.Prime → P.absNorm ≤ T →
        ∀ b, Seven.Window.prob (fun i => localMap P (moveBy z U i) = b) ≤
          C*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/log T)) →
      ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
        WaveWide N (thinBox T) U z a ((log (log T))^2)
          (Z*(log (log T))^2/sqrt a*mass T) →
        a * tail N (thinBox T) U z a ≤ X * mass T * fourthRoot a := by
  have hD' : 0 < D := by linarith
  obtain ⟨X,hX,h⟩ := threshold_late B C (show 0 < Z/D by positivity)
  have htop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X*D,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,htop.eventually (eventually_ge_atTop 1),
    htop.eventually h] with T ht hL hl E hE N inst hN hn U hU hs z hz hr h4 hf a ha hu hw
  have : Nonempty U := hU.to_subtype
  have hi := inputs hN hn ht hL hz hD hr h4 hf
  have he : Z/D * (log (log T))^2 / sqrt a * (D*mass T) =
      Z*(log (log T))^2/sqrt a*mass T := by
    field_simp
  have hh := hw.wide hN (prime_sub T) hs
  rw [← he] at hh
  have hr' := hl E hE a ha hu hi hh
  rw [threshold_eq hN (prime_sub T) hs,← mul_assoc X D] at hr'
  exact hr'

end Quartic5.Mid

end
end

section

/-!
A common local congruence bound supplies both the fourth moment and the
pre-sieve restriction on individual sampling fibres.
-/

open Finset Real Filter
open Seven (oneDegreePrimes mem_oneDegreePrimes prime_of_prime_norm)
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Mid
open Quartic5.Field Supply Edge

variable {T : ℕ} {B C D : ℝ} {E : Finset Label} {z : Quad} {U : Finset Quad}

def Dispersion (T : ℕ) (D : ℝ) (E : Finset Label) (J : Finset Quad) : Prop :=
  ∀ P ∉ E, P.absNorm.Prime → P.absNorm ≤ T → ∀ r : O ⧸ P,
    ((J.filter fun x => Ideal.Quotient.mk P (ofQuad x) = r).card:ℝ) ≤
      D * ((P.absNorm:ℝ)^(-(1/4:ℝ)) + 1/log T) * J.card

lemma shape_card (hz : z ≠ 0) (U : Finset Quad) : (shape z U).card = U.card :=
  card_image_of_injective _ (prod_injective hz)

lemma shape_bound {R : ℝ} (h : ∀ u : U, ‖moveBy z U u‖ ≤ R) (x : Quad)
    (hx : x ∈ shape z U) : ‖x‖ ≤ R := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact h ⟨u,hu⟩

lemma Dispersion.spread (h : Dispersion T D E (shape z U)) (hz : z ≠ 0)
    (hu : U.Nonempty) (hD : 0 ≤ D) (hL : 1 ≤ log T) (P : Label) (he : P ∉ E)
    (hp : Prime P) (hn : P.absNorm.Prime) (ht : P.absNorm ≤ T) (b : LocalField P) :
    Seven.Window.prob (fun i => localMap P (moveBy z U i) = b) ≤
      (D*exp 1)*(exp (-sqrt (log (P.absNorm:ℝ))) + 1/log T) := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  have heq : Seven.Window.prob (fun i =>
      localMap P (moveBy z U i) = Ideal.Quotient.mk (checked P) y) =
      𝔼 x ∈ shape z U, if Ideal.Quotient.mk P (ofQuad x) = Ideal.Quotient.mk P y
        then (1:ℝ) else 0 := by
    rw [← shape_avg hz U (fun x => if Ideal.Quotient.mk P (ofQuad x) =
      Ideal.Quotient.mk P y then (1:ℝ) else 0)]
    refine expect_congr rfl fun i _ => ?_
    simp only [localMap_eq hp]
  rw [heq,expect_eq_sum_div_card,sum_boole,div_le_iff₀
    (show 0 < ((shape z U).card:ℝ) by rw [shape_card hz];exact_mod_cast hu.card_pos)]
  refine (h P he hn ht _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [mul_add]
  apply add_le_add
  · have hpos := Sieve.norm_pos hp
    have hl := log_nonneg (Sieve.norm_one hp).le
    rw [rpow_def_of_pos hpos,← exp_add,exp_le_exp]
    nlinarith only [sq_nonneg (sqrt (log (P.absNorm:ℝ))-2),sq_sqrt hl]
  exact le_mul_of_one_le_left (by positivity) (one_le_exp (by norm_num))

lemma Dispersion.fibre (h : Dispersion T D E U) (hT : 0 < (T:ℝ)) :
    Sieve.FibreBound U (oneDegreePrimes K (log T) \ E) D (1/4) (D/log T) T := by
  intro P hP _ _ v
  obtain ⟨hp,he⟩ := mem_sdiff.mp hP
  obtain ⟨hn,ht⟩ := (mem_oneDegreePrimes K).mp hp
  rw [exp_log hT] at ht
  exact (h P he hn (Nat.cast_le.mp ht) v).trans_eq (by ring)

private lemma mesh_late (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, D/L * L^((1/4:ℝ)/2) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (D^2)] with L hl hd
  have hl' : 0 < L := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hl',one_mul]
  have h₁ : L^((1/4:ℝ)/2) ≤ sqrt L := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h₂ := (le_abs_self D).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hd))
  exact (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans_eq (mul_self_sqrt hl'.le)

private lemma fourth_scale {V : ℝ} (hc : 0 < C) (h : V ≤ C*(2*((2*T:ℕ):ℝ)+1)^4 / log T^4)
    (hl : 1 ≤ log T) :
    V ≤ (81+16*C)*mass T*(1/log T)^2 := by
  have hl' : 0 < log T := by linarith
  apply h.trans
  rw [mass,div_pow,one_pow]
  field_simp
  push_cast
  have hv : 2*(2*(T:ℝ))+1 ≤ 2*(2*T+1) := by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 4) hc.le).trans
  rw [mul_pow]
  linarith only [show 0 ≤ (2*(T:ℝ)+1)^4 by positivity]

theorem fourth_late (B : ℝ) (hD : 0 ≤ D) :
    ∃ X : ℝ, 81 ≤ X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ (J : Finset Quad), log T ≤ J.card →
        (∀ x ∈ J, ‖x‖ ≤ T) → Dispersion T D E J →
        (∑ x ∈ box4 ((2*T:ℕ):ℝ), (𝔼 y ∈ J, mask (thinBox T) (x-y))^4) ≤
          X * mass T * (1/log T)^2 := by
  obtain ⟨C,hC,h⟩ := Sieve.fourth_unrestricted (B:=B) hD (by norm_num : (0:ℝ)<1/4)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨81+16*C,by linarith,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (mesh_late D)] with T hT hp hl hd E he J hj hn hf
  have hp' : 0 < (T:ℝ) := by positivity
  refine fourth_scale hC (hT (2*T) (by omega) (oneDegreePrimes K (log T) \ E) E ?_ ?_
    he J (D/log T) (mask (thinBox T)) hj hn (by change 1 ≤ log T at hl; positivity)
    hd (hf.fibre hp') ?_ ?_) hl
  · intro P hP
    exact prime_of_prime_norm K ((mem_oneDegreePrimes K).mp (mem_sdiff.mp hP).1).1
  · intro P hpn hpt
    by_cases hpe : P ∈ E
    · exact Or.inr hpe
    exact Or.inl (mem_sdiff.mpr ⟨(mem_oneDegreePrimes K).mpr
      ⟨hpn,by rw [exp_log hp'];exact_mod_cast hpt⟩,hpe⟩)
  · intro y
    unfold mask
    split <;> norm_num
  · intro y hy
    have hym : y ∈ thinBox T := by
      by_contra hc
      exact hy (by rw [mask,ite_eq_right hc])
    obtain ⟨_,hg,hv⟩ := thinBox_mem hym
    exact ⟨hg,(Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt hv⟩


open Seven.Aux (fourthRoot)

theorem pre_wave_late (B : ℝ) {Z : ℝ} (hD : 0 < D) (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (E : Finset Label), stepMass E ≤ B →
      ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      ∀ (U : Finset Quad), log T ≤ U.card → Symmetric U →
      ∀ z : Quad, z ≠ 0 →
      (∀ u : U, ‖moveBy z U u‖ ≤ T / log T) → Dispersion T D E (shape z U) →
      ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
        WaveWide N (thinBox T) U z a ((log (log T))^2)
          (Z*(log (log T))^2/sqrt a*mass T) →
        a * tail N (thinBox T) U z a ≤ X * mass T * fourthRoot a := by
  obtain ⟨C,hC,h⟩ := fourth_late B hD.le
  obtain ⟨X,hX,ht⟩ := threshold_wave_late B (D*exp 1) hC hZ
  have htop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X,hX,?_⟩
  filter_upwards [h,ht,htop.eventually (eventually_ge_atTop 1)] with T h4 hT hl E he N
    inst hN hn U hu hs z hz hr hd
  change 1 ≤ log T at hl
  have hU : U.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith))
  have hv : ∀ x ∈ shape z U, ‖x‖ ≤ (T:ℝ) :=
    shape_bound fun u => (hr u).trans (div_le_self (by positivity) hl)
  exact hT E he hN hn U hU hs z hz hr
    (h4 E he _ (by rw [shape_card hz];exact hu) hv hd)
    (hd.spread hz hU hD.le hl)

end Quartic5.Mid

end
end
