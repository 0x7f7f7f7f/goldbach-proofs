import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup040
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup053
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup054

-- SPDX-License-Identifier: Apache-2.0

section
-- SplitArc
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}

structure Region (X M Y Q : ℕ) (Z P : ℝ) : Prop where
  positive : 0 < X
  one : 1 ≤ P
  large : 9^8 ≤ P
  left : 8*P^5 ≤ M
  right : P^2 ≤ Y
  physical : (X:ℝ) ≤ P*M*Y
  height : 2*P^20 ≤ Q
  unit : ht (1:O) ≤ M
  zpos : 0 < Z
  enough : cost*Z^6 ≤ P

def slow (X Q : ℕ) (ξ ρ : Freq) := FinitePhase (Q^8) ρ ∧ Calm ξ ρ (64*((Q:ℝ)/X))

def arc (X Q : ℕ) (ξ : Freq) := ∃ ρ, slow X Q ξ ρ

noncomputable def target (X Q : ℕ) (ξ : Freq) : Freq :=
  if h : arc X Q ξ then Classical.choose h else 1

lemma chosen (h : arc X Q ξ) : slow X Q ξ (target X Q ξ) := by
  rw [target,dif_pos h]
  exact Classical.choose_spec h

theorem Region.outside (h : Region X M Y Q Z P) (hξ : ∀ x, ‖ξ x‖ = 1)
    (ha : ∀ x ∈ cube K M, ‖a x‖ ≤ Z) (hb : ∀ y ∈ cube K Y, ‖b y‖ ≤ Z)
    (hf : ¬ arc X Q ξ) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y, a m * b y * ξ (m*y)‖ ≤ ((M:ℝ)*Y)^8 / Z := by
  obtain ⟨t,ht⟩ := Angles.tone_exists ξ hξ
  have hn : ¬ major Q X t := by
    rintro ⟨r,hr,hq,hw⟩
    have he : ξ = sound t := by ext x; exact (ht x).symm
    exact hf ⟨sound r,rational hr hq,he.symm ▸ calm hw⟩
  simpa only [ht] using minor h.positive h.one h.large h.left h.right h.physical h.height hn
    h.unit h.zpos h.enough ha hb

end
end Sixteen.Front.Arcs

end

section
-- IdealPair
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}

def congruent (I : Ideal O) (b x : O) := x-b ∈ I

lemma pair_congruent (h : IsCoprime I J) (b : O) :
    ∃ r : O, ∀ x : O, (congruent I b x ∧ x ∈ J) ↔ congruent (I*J) r x := by
  obtain ⟨u,hu,r,hr,hb⟩ := Submodule.mem_sup.mp (show b ∈ I ⊔ J from by rw [h.sup_eq]; trivial)
  have hm : b-r ∈ I := (show b-r = u by rw [← hb,add_sub_cancel_right]) ▸ hu
  refine ⟨r,fun x => ?_⟩
  rw [congruent,congruent,Ideal.mul_eq_inf_of_isCoprime h,Ideal.mem_inf]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa using I.add_mem h₁ hm, J.sub_mem h₂ hr⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨by simpa using I.sub_mem h₁ hm,by simpa using J.add_mem h₂ hr⟩

def pattern (I : Ideal O) (b : O) (A : Row) (d : Row) (x : O) :=
  if congruent I b x then hit d (divisors A x) else 0

lemma pattern_eq (hp : ∀ p ∈ A, Prime p) (hc : ∀ p ∈ A, IsCoprime I p)
    (hd : d ⊆ A) (b : O) :
    ∃ r : O, ∀ x : O, pattern I b A d x =
      if congruent (I * ∏ p ∈ d, p) r x then 1 else 0 := by
  obtain ⟨r,hr⟩ := pair_congruent (J:=∏ p ∈ d, p)
    (IsCoprime.prod_right fun p h => hc p (hd h)) b
  have hu (x) : x ∈ ∏ p ∈ d, p ↔ ∀ p ∈ d, x ∈ p := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun p hp' q hq =>
      Project.coprime (hp p (hd hp')) (hp q (hd hq)))]
    simp [Ideal.mem_iInf]
  refine ⟨r,fun x => ?_⟩
  have hv (p) (h : p ∈ d) : p ∈ divisors A x ↔ x ∈ p := by
    simp [divisors,hd h]
  rw [pattern,← hr,hu,hit_eq,hitAll]
  simp_rw [show (∀ p ∈ d, p ∈ divisors A x) ↔ ∀ p ∈ d, x ∈ p from
    forall_congr' fun p => forall_congr' (hv p)]
  split_ifs <;> tauto

end
end Sixteen.Front.Brun

end

section
-- BlockPrime
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}

def slice (I : Ideal O) (b y : O) (n : ℕ) (f : O → ℝ) :=
  ∑ u ∈ cubeBase n, if congruent I b (y-u) then f (y-u) else 0

lemma residue (hi : I ≠ 0) (hI : I.absNorm < H^8) (hb : geoConst K * H ≤ B)
    (hn : 0 < n) (he : 32*B ≤ ε*(n:ℝ)) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (b y : O) :
    |slice I b y n (fun _ => 1) / (n:ℝ)^8 - 1/(I.absNorm:ℝ)| ≤ ε*(1/I.absNorm) := by
  let _ : Finite (O ⧸ I) := (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos hi).ne'
  let _ := Fintype.ofFinite (O ⧸ I)
  let τ := (Ideal.Quotient.mk I).toAddMonoidHom
  have hr : Radius τ B := by
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,hv,hv'⟩ := tiny_residue hi hI hb x
    exact ⟨v,(Ideal.Quotient.eq.mpr hv).symm,hv'⟩
  have hu := points_rel hr hn he he₀ he₁ (τ (y-b))
  have hc : Fintype.card (O ⧸ I) = I.absNorm := by
    rw [←Nat.card_eq_fintype_card,←Submodule.cardQuot_apply,←Ideal.absNorm_apply]
  have hh (u : O) : τ u = τ (y-b) ↔ congruent I b (y-u) := by
    rw [eq_comm]
    change Ideal.Quotient.mk I (y-b) = Ideal.Quotient.mk I u ↔ _
    rw [Ideal.Quotient.eq,congruent,sub_right_comm]
  simpa only [points,slice,hc,hh] using hu

structure Fit (I : Ideal O) (A : Row) (n D H B : ℕ) (L ε : ℝ) : Prop where
  full : RangeInfo A L
  apart : ∀ p ∈ A, IsCoprime I p
  nz : I ≠ 0
  npos : 0 < n
  dpos : 1 ≤ D
  cost : I.absNorm * (D*D) < H^8
  ht : geoConst K * H ≤ B
  slack : 32*B ≤ ε*(n:ℝ)
  error : 0 ≤ ε
  unit : ε ≤ 1

def share (d : Row) := ∏ p ∈ d, prob p

lemma share_eq (d : Row) : share d = 1/(normD d:ℝ) := by
  rw [share,normD,Nat.cast_prod]
  simp [prob,prod_div_distrib]

end
end Sixteen.Front.Brun

end

section
-- CoarseBand
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}

lemma Fit.moment (h : Fit I A n D H B L ε) (hd : d ⊆ A) (hq : normD d ≤ D*D) (b y : O) :
    |slice I b y n (fun x => hit d (divisors A x)) / (n:ℝ)^8 - share d / I.absNorm| ≤
      ε*(share d / I.absNorm) := by
  let J := I * ∏ p ∈ d, p
  have hn : J.absNorm = I.absNorm * normD d := by rw [normD]; simp [J,map_prod]
  have hj : J ≠ 0 :=
    mul_ne_zero h.nz (Finset.prod_ne_zero_iff.mpr fun p hp => (h.full.prime p (hd hp)).ne_zero)
  obtain ⟨r,hr⟩ := pattern_eq h.full.prime h.apart hd b
  have hs : slice I b y n (fun x => hit d (divisors A x)) = slice J r y n (fun _ => 1) :=
    sum_congr rfl fun u _ => hr (y-u)
  have hv : share d / I.absNorm = 1/(J.absNorm:ℝ) := by
    rw [hn,Nat.cast_mul,share_eq,div_div,mul_comm]
  rw [hv,hs]
  exact residue hj (hn.trans_lt ((Nat.mul_le_mul_left _ hq).trans_lt h.cost))
    h.ht h.npos h.slack h.error h.unit r y

lemma avg_eq (A : Row) (a : Row → ℝ) :
    selMean A (Sieve.blend A a hit) = ∑ d ∈ A.powerset, a d * share d := by
  rw [from_hits,main_term]
  simp [Sieve.translate,share]

lemma spread_eq (A : Row) (a : Row → ℝ) (I : Ideal O) (b y : O) (n : ℕ) :
    slice I b y n (fun x => Sieve.blend A a hit (divisors A x)) =
      ∑ d ∈ A.powerset, a d * slice I b y n (fun x => hit d (divisors A x)) := by
  simp only [slice,blend,mul_sum]
  rw [sum_comm (s:=A.powerset)]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : congruent I b (y-u) <;> simp [h]

lemma pattern_cost (h : Fit I A n D H B L ε) (hc : Band A (D*D) 1 a)
    (hd : d ∈ A.powerset) (b y : O) :
    |a d * slice I b y n (fun x => hit d (divisors A x)) / (n:ℝ)^8 -
      a d * share d / I.absNorm| ≤ (ε/I.absNorm) * ∏ p ∈ d, (16*prob p) := by
  have he := h.error
  have hn : 0 ≤ share d := prod_nonneg fun p _ => prob_nn p
  rw [div_eq_mul_inv,div_eq_mul_inv, mul_assoc,mul_assoc,←mul_sub,abs_mul,
    ←div_eq_mul_inv,←div_eq_mul_inv]
  by_cases ha : a d = 0
  · rw [ha,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => mul_nonneg (by norm_num) (prob_nn _)))
  refine (mul_le_mul (hc.bound _ hd) (h.moment (mem_powerset.mp hd)
    (hc.level _ hd ha) _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,share]
  ring

end
end Sixteen.Front.Brun

end

section
-- Exchange
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open Sieve Project NumberField Filter Synthesis
variable {A J B d : Row} {D E M : ℕ} {P Q : Ideal O} {x y z : O} {a b u L R : ℝ}

def value (d : Row) := ∏ P ∈ d, selCost P
def reduced (A : Row) (D : ℕ) (P : Ideal O) :=
  (selPack A D).filter (fun d => P ∈ d)

lemma packed (h : d ∈ selPack A D) : d ⊆ A ∧ normD d ≤ D :=
  ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma smaller (hp : ∀ P ∈ A, Prime P) (h : d ∈ reduced A D P) :
    d.erase P ⊆ A ∧ P.absNorm * normD (d.erase P) ≤ D := by
  obtain ⟨hd,h₁⟩ := mem_filter.mp h
  exact ⟨(erase_subset _ _).trans (packed hd).1,by
    rw [normD,mul_prod_erase _ _ h₁]; exact (packed hd).2⟩

lemma value_nonneg (hp : ∀ P ∈ A, Prime P) (h : d ⊆ A) : 0 ≤ value d :=
  prod_nonneg fun P hP => (selCost_pos (hp P (h hP))).le

structure BandBelow (A J : Row) (P : Ideal O) (D : ℕ) : Prop where
  prime : ∀ Q ∈ A, Prime Q
  stem : P ∈ A
  inside : J ⊆ A
  lower : ∀ Q ∈ J, D < P.absNorm * Q.absNorm
  upper : ∀ Q ∈ J, Q.absNorm ≤ P.absNorm

lemma BandBelow.avoids (h : BandBelow A J P D) (hd : d ∈ reduced A D P)
    (hq : Q ∈ J) : Q ∉ d.erase P := by
  intro hx
  obtain ⟨hs,hu⟩ := smaller h.prime hd
  have hh := normD_mono h.prime hs (singleton_subset_iff.mpr hx)
  rw [normD,prod_singleton] at hh
  exact (h.lower Q hq).not_ge ((Nat.mul_le_mul_left _ hh).trans hu)

lemma BandBelow.move (h : BandBelow A J P D) (hd : d ∈ reduced A D P)
    (hq : Q ∈ J) :
    insert Q (d.erase P) ∈ selPack A D := by
  obtain ⟨hs,hu⟩ := smaller h.prime hd
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (h.inside hq) hs),?_⟩
  rw [prod_insert (h.avoids hd hq)]
  exact (Nat.mul_le_mul_right _ (h.upper Q hq)).trans hu


end
end Sixteen.Front.Strict

end

section
-- Discount
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open Sieve Project NumberField Filter Synthesis
variable {A J B d : Row} {D E M : ℕ} {P Q : Ideal O} {x y z : O} {a b u L R : ℝ}

def moveOne (P : Ideal O) (e : Row × Ideal O) := insert e.2 (e.1.erase P)

lemma BandBelow.inject (h : BandBelow A J P D) :
    Set.InjOn (moveOne P) (↑(reduced A D P ×ˢ J) : Set (Row × Ideal O)) := by
  rintro ⟨d,Q⟩ hd ⟨e,R⟩ he hm
  obtain ⟨hd,hQ⟩ := mem_product.mp hd
  obtain ⟨he,hR⟩ := mem_product.mp he
  change insert Q (d.erase P) = insert R (e.erase P) at hm
  have hh : Q = R := by
    by_contra hn
    exact h.avoids he hQ ((mem_insert.mp (hm ▸ mem_insert_self Q (d.erase P) :
      Q ∈ insert R (e.erase P))).resolve_left hn)
  subst R
  have h' := congrArg (fun s : Row => s.erase Q) hm
  rw [erase_insert (h.avoids hd hQ),erase_insert (h.avoids he hQ)] at h'
  have h₁ := (mem_filter.mp hd).2
  have h₂ := (mem_filter.mp he).2
  dsimp only at h₁ h₂ h'
  have hde : d = e := by rw [← insert_erase h₁,h',insert_erase h₂]
  rw [hde]

lemma BandBelow.discount (h : BandBelow A J P D) :
    (∑ d ∈ reduced A D P, value (d.erase P)) * (∑ Q ∈ J, selCost Q) ≤ selG A D := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_le_sum_of_injOn (moveOne P) h.inject ?_ ?_ ?_
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact h.move (mem_product.mp hx).1 (mem_product.mp hx).2
  · intro x hx
    have hQ := h.avoids (mem_product.mp hx).1 (mem_product.mp hx).2
    unfold value moveOne
    rw [prod_insert hQ,mul_comm]
  · intro d hd _
    exact value_nonneg h.prime (packed hd).1

lemma BandBelow.discount_le (h : BandBelow A J P D)
    (hj : 4 ≤ ∑ Q ∈ J, selCost Q) :
    4 * (∑ d ∈ reduced A D P, value (d.erase P)) ≤ selG A D := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hj (sum_nonneg fun _ hd =>
    value_nonneg h.prime (smaller h.prime hd).1)).trans h.discount


end
end Sixteen.Front.Strict

end

section
-- SingleHit
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open Sieve Project NumberField Filter Synthesis
variable {A J B d : Row} {D E M : ℕ} {P Q : Ideal O} {x y z : O} {a b u L R : ℝ}

lemma singleton_basis (P : Ideal O) (d : Row) :
    selBasis d {P} = value d -
      (if P ∈ d then (1+selCost P) * value (d.erase P) else 0) := by
  have he (e : Row) (h : P ∉ e) : selBasis e {P} = value e := by
    refine prod_congr rfl fun Q hQ => ?_
    exact ite_eq_right fun hn : Q ∈ ({P} : Row) => h ((mem_singleton.mp hn) ▸ hQ)
  by_cases hd : P ∈ d
  · rw [ite_eq_left hd]
    have hb : selBasis d {P} = selAtom P {P} * selBasis (d.erase P) {P} :=
      (mul_prod_erase _ (fun Q => selAtom Q {P}) hd).symm
    have hv : value d = selCost P * value (d.erase P) :=
      (mul_prod_erase _ selCost hd).symm
    rw [hb,hv,he _ (notMem_erase _ _),selAtom,ite_eq_left (mem_singleton_self _)]
    ring
  rw [ite_eq_right hd,sub_zero,he d hd]

lemma singleton_weight (P : Ideal O) (A : Row) (D : ℕ) :
    selWeight A D {P} =
      (selG A D - (1+selCost P)*(∑ d ∈ reduced A D P, value (d.erase P))) / selG A D := by
  unfold selWeight reduced
  simp only [singleton_basis,sum_sub_distrib,mul_sum,sum_filter,mul_ite,mul_zero]
  rfl

lemma BandBelow.response (h : BandBelow A J P D) (hD : 1 ≤ D)
    (hj : 4 ≤ ∑ Q ∈ J, selCost Q) :
    1/2 ≤ selWeight A D {P} := by
  have hg := zero_lt_one.trans_le (selG_ge_one h.prime hD)
  rw [singleton_weight,le_div_iff₀ hg]
  have hn : 0 ≤ ∑ d ∈ reduced A D P, value (d.erase P) :=
    sum_nonneg fun d hd => value_nonneg h.prime (smaller h.prime hd).1
  linarith only [h.discount_le hj,
    mul_le_mul_of_nonneg_right (selCost_le_one (h.prime P h.stem)) hn]

lemma positive_on_single (hp : ∀ Q ∈ A, Prime Q) (hD : 1 ≤ D)
    (hs : B ⊆ ({P} : Row)) (hb : B ⊆ A)
    (hj : J ⊆ A) (hx : ∀ Q ∈ J, D < P.absNorm * Q.absNorm)
    (hy : ∀ Q ∈ J, Q.absNorm ≤ P.absNorm) (hm : 4 ≤ ∑ Q ∈ J, selCost Q) :
    1/2 ≤ selWeight A D B := by
  rcases B.eq_empty_or_nonempty with he|he
  · rw [he,selWeight_prime hp hD (by simp)]; norm_num
  obtain ⟨Q,hQ⟩ := he
  have hq := mem_singleton.mp (hs hQ)
  subst Q
  have hh : BandBelow A J P D := ⟨hp,hb hQ,hj,hx,hy⟩
  rw [show B = {P} from Subset.antisymm hs (singleton_subset_iff.mpr hQ)]
  exact hh.response hD hm


end
end Sixteen.Front.Strict

end

section
-- BandExist
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open Sieve Project NumberField Filter Synthesis
variable {A J B d : Row} {D E M : ℕ} {P Q : Ideal O} {x y z : O} {a b u L R : ℝ}
open Seven (oneDegreeBand mem_oneDegreeBand mertens_oneDegreeBand prime_of_prime_norm)

def ample (L a : ℝ) := oneDegreeBand K (a*L) (L/5)

theorem width :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ ∀ᶠ L : ℝ in atTop,
      4 ≤ ∑ Q ∈ ample L a, selCost Q := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  let a : ℝ := min (1/100) (1/5 / exp (4+C))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have h₁ : a ≤ 1/100 := min_le_left _ _
  have h₂ : a*exp (4+C) ≤ 1/5 := (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
  refine ⟨a,ha,h₁,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually h, eventually_gt_atTop 0]
    with L hL hl
  have h₃ : a*L ≤ L/5 := by nlinarith
  have h₄ : 4+C ≤ log (L/5/(a*L)) := by
    rw [le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₂ hl.le]
  have h₅ := (abs_le.mp (hL (L/5) h₃)).1
  change -C ≤ (∑ Q ∈ ample L a, 1/(Ideal.absNorm Q:ℝ)) - log (L/5/(a*L)) at h₅
  refine le_trans (b:=∑ Q ∈ ample L a, 1/(Ideal.absNorm Q:ℝ)) (by linarith) ?_
  refine sum_le_sum fun Q hQ => ?_
  have hp := prime_of_prime_norm K ((mem_oneDegreeBand K).mp hQ).1
  have hq : (2:ℝ) ≤ Q.absNorm := by exact_mod_cast two_le_absNorm_of_prime hp
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma ample_sub (he : M ≤ exp (a*L)) (hh : exp (L/5) ≤ E) :
    ample L a ⊆ selUpper M E := by
  intro Q hQ
  obtain ⟨hp,hs,ht⟩ := (mem_oneDegreeBand K).mp hQ
  exact selUpper_mem.mpr ⟨prime_of_prime_norm K hp,Nat.cast_lt.mp (he.trans_lt hs),
    Nat.cast_le.mp (ht.trans hh)⟩

lemma ample_cmp (h : exp ((1/2-a)*L) ≤ P.absNorm) (ha : a ≤ 1/100)
    (hl : 0 ≤ L) (hd : D ≤ exp (L/2)) (hQ : Q ∈ ample L a) :
    D < P.absNorm * Q.absNorm ∧ Q.absNorm ≤ P.absNorm := by
  obtain ⟨_,hs,ht⟩ := (mem_oneDegreeBand K).mp hQ
  have he : exp (L/2) = exp ((1/2-a)*L)*exp (a*L) := by rw [← exp_add]; ring_nf
  refine ⟨?_,Nat.cast_le.mp (ht.trans ((exp_le_exp.mpr (by nlinarith)).trans h))⟩
  rw [he] at hd
  have hu := hd.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h hs (exp_pos _).le
    ((exp_pos _).trans_le h))
  exact_mod_cast hu


end
end Sixteen.Front.Strict

end

section
-- Semiprime
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open Sieve Project NumberField Filter Synthesis
variable {A J B d : Row} {D E M : ℕ} {P Q : Ideal O} {x y z : O} {a b u L R : ℝ}

lemma divides_prime (hp : Prime x) (hP : Prime P) (hx : x ∈ P) : P = spanI x := by
  have hm : (spanI x).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have hle : spanI x ≤ P := by rw [spanI,Ideal.span_singleton_le_iff_mem]; exact hx
  exact (hm.eq_of_le (Ideal.isPrime_of_prime hP).ne_top hle).symm

lemma single (hx : Prime x) (hy : Prime y) (hu : E < nrm y) :
    divisors (selUpper M E) (x*y) ⊆ ({spanI x} : Row) := by
  intro P hp
  obtain ⟨hq,hxy⟩ := mem_filter.mp hp
  have hP := selUpper_prime _ _ _ hq
  exact mem_singleton.mpr (divides_prime hx hP
    (((Ideal.isPrime_of_prime hP).mem_or_mem hxy).resolve_right
      (Placement.prime_large hy hP ((selUpper_mem.mp hq).2.2.trans_lt hu))))

lemma clean_pair (hx : Prime x) (hy : Prime y)
    (hs : J ⊆ selPrimes M) (hl : M < nrm x) (hr : M < nrm y) :
    Project.avoid J (x*y) = 1 := by
  refine prod_eq_one fun P hp => ?_
  obtain ⟨hP,hn⟩ := selPrimes_mem.mp (hs hp)
  have hh : x*y ∉ P := fun h => ((Ideal.isPrime_of_prime hP).mem_or_mem h).elim
    (Placement.prime_large hx hP (hn.trans_lt hl))
    (Placement.prime_large hy hP (hn.trans_lt hr))
  simp [hh]

theorem semiprime (hx : Prime x) (hy : Prime y) (hl : exp ((1/2-a)*L) ≤ nrm x)
    (hu : E < nrm y) (ha : a ≤ 1/100)
    (hL : 0 ≤ L) (hd : D ≤ exp (L/2)) (hD : 1 ≤ D)
    (he : M ≤ exp (a*L)) (hh : exp (L/5) ≤ E)
    (hm : 4 ≤ ∑ Q ∈ ample L a, selCost Q) :
    1/2 ≤ selWeight (selUpper M E) D (divisors (selUpper M E) (x*y)) := by
  have hs : exp ((1/2-a)*L) ≤ (spanI x).absNorm := by rw [absNorm_spanI]; exact hl
  exact positive_on_single (selUpper_prime _ _) hD (single hx hy hu)
    (filter_subset _ _) (ample_sub he hh)
    (fun _ hq => (ample_cmp hs ha hL hd hq).1) (fun _ hq => (ample_cmp hs ha hL hd hq).2) hm


end
end Sixteen.Front.Strict

end

section
-- SliceBound
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}

lemma avg_bound (h : Fit I A n D H B L ε) (hc : Band A (D*D) 1 a) (b y : O) :
    |slice I b y n (fun x => blend A a hit (divisors A x)) / (n:ℝ)^8 -
      selMean A (blend A a hit) / I.absNorm| ≤ (ε/I.absNorm)*L^32 := by
  rw [avg_eq,spread_eq,sum_div,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d hd => pattern_cost h hc hd b y).trans ?_)
  rw [←mul_sum]
  have he := h.error
  exact mul_le_mul_of_nonneg_left (duty h.full) (by positivity)

def divisorTest (A : Row) (D : ℕ) (x : O) := (selWeight A D (divisors A x))^2

lemma Fit.upper (h : Fit I A n D H B L ε) (b y : O) :
    slice I b y n (divisorTest A D) / (n:ℝ)^8 ≤
      (1/selG A D + ε*L^32)/I.absNorm := by
  have hp := h.full.prime
  have hh := (selWeight_poly hp h.dpos).mul (selWeight_poly hp h.dpos)
    (fun P hP => absNorm_pos (hp _ hP).ne_zero) (by norm_num) (by norm_num)
  norm_num at hh
  obtain ⟨a,ha,hv⟩ := hit_iff.mp hh
  have hc := avg_bound h ha b y
  rw [←hv] at hc
  unfold divisorTest
  simp only [sq]
  change |slice I b y n (fun x => selWeight A D (divisors A x)*selWeight A D (divisors A x)) /
    (n:ℝ)^8 - selCov A D D / I.absNorm| ≤ _ at hc
  rw [selCov_self hp h.dpos] at hc
  rw [add_div,mul_div_right_comm]
  linarith only [(abs_le.mp hc).2]

def isLarge (D : ℕ) (x : O) : ℝ := if Prime x ∧ D < nrm x then 1 else 0

lemma sieve_dominates (hp : ∀ p ∈ A, Prime p) (hA : ∀ p ∈ A, Ideal.absNorm p ≤ D)
    (hD : 1 ≤ D) (x : O) : isLarge D x ≤ divisorTest A D x := by
  unfold isLarge divisorTest
  split
  · rename_i h
    rw [selWeight_prime hp hD,one_pow]
    exact disjoint_left.mpr fun p hp' hx => h.2.not_ge (by
      have ht := hA p hp'
      rwa [Strict.divides_prime h.1 (hp p hp') (mem_filter.mp hx).2,absNorm_spanI] at ht)
  exact sq_nonneg _

lemma Fit.prime_upper (h : Fit I A n D H B L ε)
    (hA : ∀ p ∈ A, Ideal.absNorm p ≤ D) (b y : O) :
    slice I b y n (isLarge D) / (n:ℝ)^8 ≤
      (1/selG A D + ε*L^32)/I.absNorm := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (h.upper b y)
  refine sum_le_sum fun i hi => ?_
  split
  · exact sieve_dominates h.full.prime hA h.dpos _
  exact le_rfl

end
end Sixteen.Front.Brun

end

section
-- UnitRatio
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}

lemma unit_ratio {R S : Type*} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (φ : R →+* S) (hφ : Function.Surjective φ) :
    Nat.card Rˣ * Nat.card S ≤ Nat.card Sˣ * Nat.card R := by
  choose r hr using hφ
  let f : Rˣ × S → Sˣ × R := fun x => (Units.map φ x.1, x.1.val + r x.2)
  have hf : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    have hu : φ u = φ v := congrArg Units.val (congrArg Prod.fst h)
    have hv : u.val + r x = v.val + r y := congrArg Prod.snd h
    have hw := congrArg φ hv
    rw [map_add,map_add,hr,hr,hu] at hw
    have he := add_left_cancel hw
    subst y
    exact Prod.ext (Units.ext (add_right_cancel hv)) rfl
  rw [←Nat.card_prod,←Nat.card_prod]
  exact Nat.card_le_card_of_injective _ hf

lemma finite_res (hi : I ≠ 0) : Finite (O ⧸ I) :=
  (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos hi).ne'

lemma ideal_ratio (hi : I ≠ 0) (hle : I ≤ J) :
    Nat.card (O ⧸ I)ˣ * J.absNorm ≤ Nat.card (O ⧸ J)ˣ * I.absNorm := by
  have hj : J ≠ 0 := ne_zero_of_dvd_ne_zero hi (Ideal.dvd_iff_le.mpr hle)
  let _ := finite_res hi
  let _ := finite_res hj
  have hs : Function.Surjective (Ideal.Quotient.factor hle) := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I x,rfl⟩
  have h := unit_ratio _ hs
  rwa [←Submodule.cardQuot_apply,←Ideal.absNorm_apply,←Submodule.cardQuot_apply,
    ←Ideal.absNorm_apply] at h

lemma rad_eq (hp : ∀ P ∈ A, Prime P) :
    (∏ P ∈ A, P) = ⨅ P : A, (P : Ideal O) := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun p hp' q hq => coprime (hp p hp') (hp q hq))]
  rw [iInf_subtype]

lemma rad_units (hp : ∀ P ∈ A, Prime P) :
    Nat.card (O ⧸ (∏ P ∈ A, P))ˣ = ∏ P ∈ A, (P.absNorm - 1) := by
  let _ (P : A) : Finite (O ⧸ (P : Ideal O)) := finite_res (hp _ P.property).ne_zero
  let _ (P : A) : Fintype (O ⧸ (P : Ideal O))ˣ := Fintype.ofFinite _
  let e := (Ideal.quotEquivOfEq (rad_eq hp)).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun P : A => (P : Ideal O))
      (fun P Q hne => coprime (hp _ P.property) (hp _ Q.property)
        (fun he => hne (Subtype.ext he))))
  rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
    Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  have h (P : A) : Fintype.card (O ⧸ (P : Ideal O))ˣ = P.val.absNorm - 1 := by
    rw [←Nat.card_eq_fintype_card, residue_units_card (hp P P.property)]
  simp_rw [h]
  exact Finset.prod_attach A (fun P : Ideal O => P.absNorm - 1)

end
end Sixteen.Front.Brun

end

section
-- RadicalCost
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}

def phi (I : Ideal O) : ℝ := Nat.card (O ⧸ I)ˣ

lemma phi_pos (hi : I ≠ 0) : 0 < phi I := by
  let _ := finite_res hi
  exact Nat.cast_pos.mpr Nat.card_pos

lemma phi_le (hi : I ≠ 0) : phi I ≤ I.absNorm := by
  let _ := finite_res hi
  have h := Nat.card_le_card_of_injective Units.val (Units.val_injective (α:=O ⧸ I))
  rw [←Submodule.cardQuot_apply,←Ideal.absNorm_apply] at h
  exact Nat.cast_le.mpr h

lemma radical_cost (hp : ∀ P ∈ S, Prime P) (hi : I ≠ 0) (hv : ∀ P ∈ S, I ≤ P) :
    phi I ≤ primeDensity S * I.absNorm := by
  let J := ∏ P ∈ S, P
  have hj : J ≠ 0 := prod_ne_zero_iff.mpr fun P h => (hp _ h).ne_zero
  have hle : I ≤ J := by rw [show J = _ from rad_eq hp]; exact le_iInf fun p => hv _ p.property
  have h₁ : phi I * J.absNorm ≤ phi J * I.absNorm :=
    by unfold phi; exact_mod_cast ideal_ratio hi hle
  have hh : phi J = primeDensity S * J.absNorm := by
    rw [phi,primeDensity,show J = ∏ P ∈ S, P from rfl,rad_units hp,map_prod,Nat.cast_prod,
      Nat.cast_prod,←prod_mul_distrib]
    refine prod_congr rfl fun P hP => ?_
    have hpos := absNorm_pos (hp P hP).ne_zero
    rw [Nat.cast_sub hpos,Nat.cast_one,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (absNorm_pos hj) : 0 < (J.absNorm:ℝ))
  rw [hh,mul_right_comm (primeDensity S)] at h₁
  exact h₁

lemma smaller {P : Ideal O} (hp : Prime P) (h : ¬IsCoprime I P) : I ≤ P := by
  have hm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hh : P = I ⊔ P := hm.eq_of_le (mt Ideal.isCoprime_iff_sup_eq.mpr h) le_sup_right
  exact le_sup_left.trans_eq hh.symm

end
end Sixteen.Front.Brun

end

section
-- ClassSieve
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}

lemma outer_ratio {r u g x y v : ℝ} (hu : 0 < u) (hg : 0 < g) (hx : 0 < x) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (h : y ≤ u) (h' : y ≤ r*u) (hb : r*x ≤ g)
    (ht : t ≤ (1/g + v)/u) : y*t ≤ 1/x + v := by
  refine (mul_le_mul_of_nonneg_left ht hy).trans ?_
  rw [add_div,mul_add]
  refine add_le_add ?_ ?_
  · rw [←mul_div_assoc,div_le_iff₀ hu,←mul_div_assoc,mul_one,div_mul_eq_mul_div,one_mul,le_div_iff₀ hx,
      div_mul_eq_mul_div,div_le_iff₀ hg]
    linarith only [mul_le_mul_of_nonneg_right h' hx.le,mul_le_mul_of_nonneg_right hb hu.le]
  rw [←mul_div_assoc,div_le_iff₀ hu,mul_comm v]
  exact mul_le_mul_of_nonneg_right h hv

theorem upper (ht : 0 < t) (ht' : t < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ (I : Ideal O), I ≠ 0 →
      ∀ {n H B : ℕ} {ε : ℝ}, I.absNorm * (D*D) < H^8 → geoConst K * H ≤ B →
      0 < n → 32*B ≤ ε*(n:ℝ) → 0 ≤ ε → ε ≤ 1 → ∀ b y : O,
      phi I * (slice I b y n (isLarge D)/(n:ℝ)^8) ≤ 1/(t*Real.log D) + ε*(Real.log D)^32 := by
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [selG_eventually ht ht',hl.eventually selScale_eventually,eventually_gt_atTop 1]
    with D hG hL hD I hi n H B ε hq hb hn hs he he' b y
  let A := (selPrimes D).filter (fun P => IsCoprime I P)
  let S := selPrimes D \ A
  have hf (P) (hp : P ∈ A) : Prime P ∧ Ideal.absNorm P ≤ D :=
    selPrimes_mem.mp (mem_filter.mp hp).1
  have hp : ∀ P ∈ A, Prime P := fun P h => (hf P h).1
  have hS : ∀ P ∈ S, Prime P := fun P h => selPrimes_prime D P (mem_sdiff.mp h).1
  have hv : ∀ P ∈ S, I ≤ P := by
    intro P h
    obtain ⟨hv,hw⟩ := mem_sdiff.mp h
    exact smaller (hS P h) (fun hu => hw (mem_filter.mpr ⟨hv,hu⟩))
  have h₀ := hG A S hp hS sdiff_disjoint (by
    intro P hP hh
    exact or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨selPrimes_mem.mpr ⟨hP,hh⟩,h⟩)
  have h₁ : 1 < (D:ℝ) := by exact_mod_cast hD
  have hr : RangeInfo A (Real.log D) :=
    ⟨hp,fun P h => by rw [exp_log (by positivity)]; exact_mod_cast (hf P h).2,hL⟩
  have hh : Fit I A n D H B (Real.log D) ε :=
    ⟨hr,fun _ h => (mem_filter.mp h).2,hi,hn,hD.le,hq,hb,hs,he,he'⟩
  exact outer_ratio (Nat.cast_pos.mpr (absNorm_pos hi)) (zero_lt_one.trans_le (selG_ge_one hp hD.le))
    (mul_pos ht (log_pos h₁)) (by positivity) (phi_pos hi).le (phi_le hi)
    (radical_cost hS hi hv) h₀ (hh.prime_upper (fun P h => (hf P h).2) b y)

end
end Sixteen.Front.Brun

end

section
-- PrimeLevel
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}
variable {δ T c : ℝ}

lemma beats_power (hc : 0 < c) (k : ℕ) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, M*T^k ≤ exp (c*T) := by
  let b := |M|+1
  have hb : 0 < b := by unfold b; positivity
  have h := (Real.isLittleO_pow_exp_atTop (n:=k)).bound (div_pos (pow_pos hc k) hb)
  filter_upwards [(tendsto_id.const_mul_atTop hc).eventually h,eventually_ge_atTop (0:ℝ)]
    with T hh ht
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg (pow_nonneg (mul_nonneg hc.le ht) k),
    abs_of_pos (Real.exp_pos _)] at hh
  rw [mul_pow,div_mul_eq_mul_div,le_div_iff₀ hb] at hh
  have hv : M ≤ b := by unfold b; linarith [le_abs_self M]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hc k)
  linarith only [hh]

def threshold (δ T : ℝ) := ⌊exp ((4-12*δ)*T)⌋₊

lemma threshold_bound (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ T : ℝ in atTop, exp ((4-13*δ)*T) ≤ threshold δ T ∧
      (threshold δ T:ℝ) ≤ exp ((4-12*δ)*T) := by
  filter_upwards [beats hd 2,eventually_gt_atTop (0:ℝ)] with T ht ht'
  have hv : 1 ≤ exp ((4-13*δ)*T) := one_le_exp_iff.mpr
    (mul_nonneg (by linarith) ht'.le)
  have hu := mul_le_mul_of_nonneg_left ht (exp_pos ((4-13*δ)*T)).le
  rw [←exp_add,show (4-13*δ)*T+δ*T = (4-12*δ)*T by ring] at hu
  exact ⟨by unfold threshold; linarith [Nat.lt_floor_add_one (exp ((4-12*δ)*T))],
    Nat.floor_le (exp_pos _).le⟩

lemma threshold_large (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    Tendsto (threshold δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by linarith : 0 < 4-12*δ)))

lemma threshold_log (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ T : ℝ in atTop, (4-13*δ)*T ≤ log (threshold δ T) ∧ log (threshold δ T) ≤ 4*T := by
  filter_upwards [threshold_bound hd hd',eventually_gt_atTop (0:ℝ)] with T h ht
  have hu := (exp_pos _).trans_le h.1
  exact ⟨(le_log_iff_exp_le hu).mpr h.1,(log_le_iff_le_exp hu).mpr
    (h.2.trans (exp_le_exp.mpr (by linarith [mul_pos hd ht])))⟩

end
end Sixteen.Front.Brun

end

section
-- PrimeBudget
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}
variable {δ T c : ℝ}

lemma prime_budget (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, exp ((1-δ)*T) ≤ n → ∀ I : Ideal O, I.absNorm ≤ exp (δ*T) →
      ∃ H B : ℕ, I.absNorm * (threshold δ T * threshold δ T) < H^8 ∧ geoConst K * H ≤ B ∧
        32*B ≤ exp (-(δ/2*T))*(n:ℝ) := by
  have hg := geoConst_pos K
  filter_upwards [threshold_bound hd hd',beats (half_pos hd) (32*(geoConst K*2+1)),
    eventually_gt_atTop (0:ℝ)] with T hu hb ht n hn I hi
  let R := exp ((1-2*δ)*T)
  let H := ⌈R⌉₊
  let B := ⌈geoConst K*H⌉₊
  have h₁ : 1 ≤ R := one_le_exp_iff.mpr (mul_nonneg (by linarith) ht.le)
  have hH : R ≤ H := Nat.le_ceil R
  have hH' : (H:ℝ) ≤ 2*R := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R)).le.trans (by linarith)
  refine ⟨H,B,?_,Nat.le_ceil _,?_⟩
  · have hh := mul_le_mul hi (mul_self_le_mul_self (Nat.cast_nonneg _) hu.2)
      (by positivity) (exp_pos _).le
    have h' : exp (δ*T)*(exp ((4-12*δ)*T)*exp ((4-12*δ)*T)) < R^8 := by
      unfold R
      rw [←exp_nat_mul,←exp_add,←exp_add,exp_lt_exp]
      push_cast
      linarith only [mul_pos hd ht]
    exact_mod_cast (hh.trans_lt (h'.trans_le
      (pow_le_pow_left₀ (by linarith : 0 ≤ R) hH 8)))
  · have hh : (B:ℝ) ≤ geoConst K * H + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
    have he := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ R)
    have hv : 32*B ≤ 32*(geoConst K*2+1)*R := by
      linarith only [hh,h₁,mul_le_mul_of_nonneg_left hH' hg.le]
    exact (hv.trans he).trans_eq (by unfold R; rw [←exp_add,←exp_add]; congr 1; ring)

lemma prime_tail (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ T : ℝ in atTop, 8*T*(exp (-(δ/2*T))*log (threshold δ T)^32) ≤ δ*((dedekindZeta_residue K)⁻¹) := by
  have hk := inv_pos.mpr (dedekindZeta_residue_pos K)
  filter_upwards [threshold_log hd hd',eventually_gt_atTop (0:ℝ),
    beats_power (half_pos hd) 33 (8*4^32/(δ*((dedekindZeta_residue K)⁻¹)))] with T h ht h'
  have hm := pow_le_pow_left₀ (log_natCast_nonneg _) h.2 32
  rw [exp_neg,inv_mul_eq_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h'
  rw [mul_pow]
  linarith only [h']

end
end Sixteen.Front.Brun

end

section
-- PrimeMaximum
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}
variable {δ T c : ℝ}

lemma prime_rate (hd : 0 < δ) (hd' : δ ≤ 1/100) (ht : 0 < T) (h : (4-13*δ)*T ≤ L) :
    8*T*(1/((1-δ)*dedekindZeta_residue K*L)) ≤ (2+12*δ)*((dedekindZeta_residue K)⁻¹) := by
  have hp : 0 < 4-13*δ := by linarith
  have hl := (mul_pos hp ht).trans_le h
  have hr : 0 < 1-δ := by linarith
  have hk := dedekindZeta_residue_pos K
  have hh : (8:ℝ) ≤ (2+12*δ)*(1-δ)*(4-13*δ) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hd' hd.le,
      show 0 ≤ δ^3 by positivity]
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have he : (2+12*δ)*((dedekindZeta_residue K)⁻¹)*((1-δ)*dedekindZeta_residue K*L) = (2+12*δ)*(1-δ)*L := by
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hh ht.le,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2+12*δ)*(1-δ))]

theorem prime_maximum (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, exp ((1-δ)*T) ≤ n → ∀ I : Ideal O, I ≠ 0 →
      I.absNorm ≤ exp (δ*T) → ∀ b y : O,
      8*T*phi I*slice I b y n (isLarge (threshold δ T)) ≤ (2+13*δ)*((dedekindZeta_residue K)⁻¹)*(n:ℝ)^8 := by
  have h₀ : 0 < 1-δ := by linarith
  have hr := dedekindZeta_residue_pos K
  have h₁ := upper (mul_pos h₀ hr) (show (1-δ)*dedekindZeta_residue K < _ by
    linarith only [mul_pos hd hr])
  filter_upwards [prime_budget hd hd',prime_tail hd hd',threshold_log hd hd',
    (threshold_large hd hd').eventually h₁,eventually_gt_atTop (0:ℝ)]
    with T hb hv hl hu ht n hn I hi hI b y
  obtain ⟨H,B,hq,hB,he⟩ := hb n hn I hI
  have hp := (exp_pos _).trans_le hn
  have h := hu I hi hq hB (Nat.cast_pos.mp hp) he (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) b y
  rw [←div_le_iff₀ (by positivity),mul_assoc (8*T),mul_div_assoc,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  linarith only [prime_rate hd hd' ht hl.1,hv]

end
end Sixteen.Front.Brun

end

section
-- PriceClass
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}
variable {δ T c : ℝ}

structure Valid (I : Ideal O) (v : ℝ) : Prop where
  nonneg : 0 ≤ v
  size : v ≤ I.absNorm
  adjust : ∀ S : Row, (∀ P ∈ S, Prime P) → (∀ P ∈ S, I ≤ P) →
    v ≤ primeDensity S * I.absNorm

lemma valid_phi (hi : I ≠ 0) : Valid I (phi I) :=
  ⟨(phi_pos hi).le,phi_le hi,fun _ h hp => radical_cost h hi hp⟩

lemma least (h : RangeInfo A L) : 1 ≤ L^4 * primeDensity A := by
  have hl : 0 < L := by linarith only [h.two]
  have he : exp (2 * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ L^4 := by
    rw [←exp_log hl,←exp_nat_mul,exp_le_exp]
    norm_num
    have hh := h.reciprocal
    unfold prob at hh
    simp only [one_div] at hh
    linarith only [hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (primeDensity_pos h.prime).le)
  rw [mul_sum,exp_sum,primeDensity,←prod_mul_distrib]
  apply one_le_prod₀
  intro P hp
  have hs : 2 ≤ (P.absNorm:ℝ) := by exact_mod_cast two_le_absNorm_of_prime (h.prime P hp)
  have hv : 1 / (P.absNorm:ℝ) ≤ 1/2 := by gcongr
  have hn : 0 ≤ 1 / (P.absNorm:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hv hn]

lemma valid_coarse (hi : I ≠ 0) (h : SelScale L) (hl : I.absNorm ≤ exp L) :
    Valid I (I.absNorm/L^4) := by
  have h₀ : 1 ≤ L := by linarith [h.1]
  refine ⟨by positivity,div_le_self (by positivity) (one_le_pow₀ h₀),fun S hp hs => ?_⟩
  have hr : RangeInfo S L :=
    ⟨hp,fun P hP => (Nat.cast_le.mpr (absNorm_le_of_dvd hi
      (Ideal.dvd_iff_le.mpr (hs P hP)))).trans hl,h⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (least hr) (Nat.cast_nonneg I.absNorm : (0:ℝ) ≤ _)]

end
end Sixteen.Front.Brun

end

section
-- GeneralPrime
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Brun
noncomputable section

open Sieve Project NumberField
variable {I J : Ideal O} {A S d : Row} {n B H Q D : ℕ} {x y b z : O}
  {L ε M t v : ℝ} {a : Row → ℝ}
variable {f : Row → ℝ}
variable {δ T c : ℝ}

theorem generic (ht : 0 < t) (ht' : t < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ (I : Ideal O), I ≠ 0 → ∀ v : ℝ, Valid I v →
      ∀ {n H B : ℕ} {ε : ℝ}, I.absNorm * (D*D) < H^8 → geoConst K * H ≤ B →
      0 < n → 32*B ≤ ε*(n:ℝ) → 0 ≤ ε → ε ≤ 1 → ∀ b y : O,
      v * (slice I b y n (isLarge D)/(n:ℝ)^8) ≤ 1/(t*Real.log D) + ε*(Real.log D)^32 := by
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [selG_eventually ht ht',hl.eventually selScale_eventually,eventually_gt_atTop 1]
    with D hG hL hD I hi v Hv n H B ε hq hb hn hs he he' b y
  let A := (selPrimes D).filter (fun P => IsCoprime I P)
  let S := selPrimes D \ A
  have hf (P) (hp : P ∈ A) : Prime P ∧ Ideal.absNorm P ≤ D :=
    selPrimes_mem.mp (mem_filter.mp hp).1
  have hp : ∀ P ∈ A, Prime P := fun P h => (hf P h).1
  have hS : ∀ P ∈ S, Prime P := fun P h => selPrimes_prime D P (mem_sdiff.mp h).1
  have hv : ∀ P ∈ S, I ≤ P := by
    intro P h
    obtain ⟨hv,hw⟩ := mem_sdiff.mp h
    exact smaller (hS P h) (fun hu => hw (mem_filter.mpr ⟨hv,hu⟩))
  have h₀ := hG A S hp hS sdiff_disjoint (by
    intro P hP hh
    exact or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨selPrimes_mem.mpr ⟨hP,hh⟩,h⟩)
  have h₁ : 1 < (D:ℝ) := by exact_mod_cast hD
  have hr : RangeInfo A (Real.log D) :=
    ⟨hp,fun P h => by rw [exp_log (by positivity)]; exact_mod_cast (hf P h).2,hL⟩
  have hh : Fit I A n D H B (Real.log D) ε :=
    ⟨hr,fun _ h => (mem_filter.mp h).2,hi,hn,hD.le,hq,hb,hs,he,he'⟩
  exact outer_ratio (Nat.cast_pos.mpr (absNorm_pos hi)) (zero_lt_one.trans_le (selG_ge_one hp hD.le))
    (mul_pos ht (log_pos h₁)) (by positivity) Hv.nonneg Hv.size
    (Hv.adjust S hS hv) h₀ (hh.prime_upper (fun P h => (hf P h).2) b y)

theorem broad (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, exp ((1-δ)*T) ≤ n → ∀ I : Ideal O, I ≠ 0 → ∀ v : ℝ, Valid I v →
      I.absNorm ≤ exp (δ*T) → ∀ b y : O,
      8*T*v*slice I b y n (isLarge (threshold δ T)) ≤ (2+13*δ)*((dedekindZeta_residue K)⁻¹)*(n:ℝ)^8 := by
  have h₀ : 0 < 1-δ := by linarith
  have hr := dedekindZeta_residue_pos K
  have h₁ := generic (mul_pos h₀ hr) (show (1-δ)*dedekindZeta_residue K < _ by
    linarith only [mul_pos hd hr])
  filter_upwards [prime_budget hd hd',prime_tail hd hd',threshold_log hd hd',
    (threshold_large hd hd').eventually h₁,eventually_gt_atTop (0:ℝ)]
    with T hb hv hl hu ht n hn I hi v Hv hI b y
  obtain ⟨H,B,hq,hB,he⟩ := hb n hn I hI
  have hp := (exp_pos _).trans_le hn
  have h := hu I hi v Hv hq hB (Nat.cast_pos.mp hp) he (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) b y
  rw [←div_le_iff₀ (by positivity),mul_assoc (8*T),mul_div_assoc,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  linarith only [prime_rate hd hd' ht hl.1,hv]

end
end Sixteen.Front.Brun

end

section
-- PrimitiveRows
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun

def rep (I : Ideal O) : (O ⧸ I) → O := Function.surjInv Ideal.Quotient.mk_surjective

@[simp] lemma mk_rep (I : Ideal O) (x : O ⧸ I) : Ideal.Quotient.mk I (rep I x) = x :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective x

lemma rep_eval (h : Period I ρ) (x : O) : ρ (rep I (Ideal.Quotient.mk I x)) = ρ x :=
  h _ _ (Ideal.Quotient.eq.mp (mk_rep I _))

lemma rep_prod (h : Period I ρ) (x y : O ⧸ I) :
    ρ (rep I (x*y)) = ρ (rep I x * rep I y) :=
  h _ _ (Ideal.Quotient.eq.mp (by simp))

def classChar (ρ : Freq) (I : Ideal O) (h : Period I ρ) : AddChar (O ⧸ I) ℂ :=
  ⟨fun x => ρ (rep I x), by simpa using rep_eval h 0, fun x y => by
    change ρ (rep I (x+y)) = _
    have he : rep I (x+y) - (rep I x + rep I y) ∈ I := Ideal.Quotient.eq.mp (by simp)
    rw [h _ _ he,AddChar.map_add_eq_mul]⟩

def row (ρ : Freq) (I : Ideal O) (h : Period I ρ) (x : O ⧸ I) : AddChar (O ⧸ I) ℂ :=
  (classChar ρ I h).compAddMonoidHom (AddMonoidHom.mulLeft x)

lemma eval_row (h : Period I ρ) (x y : O) :
    row ρ I h (Ideal.Quotient.mk I x) (Ideal.Quotient.mk I y) = ρ (x*y) := by
  change ρ (rep I (Ideal.Quotient.mk I x * Ideal.Quotient.mk I y)) = _
  rw [←map_mul,rep_eval h]

lemma injective (he : I = modulus ρ) (h : Period I ρ) : Function.Injective (row ρ I h) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  rw [he]
  intro v
  have hu : ρ (a*v) = ρ (b*v) := by rw [←eval_row h,←eval_row h,hxy]
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,hu,← AddChar.map_add_eq_mul]
  simp

end
end Sixteen.Front.Arcs

end

section
-- TableCost
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable [Fintype (O ⧸ I)] {A B : (O ⧸ I) → ℂ}

lemma cardinal (I : Ideal O) [Fintype (O ⧸ I)] :
    Fintype.card (O ⧸ I) = I.absNorm := by
  rw [←Nat.card_eq_fintype_card,←Submodule.cardQuot_apply,←Ideal.absNorm_apply]

lemma table_sq (he : I = modulus ρ) (h : Period I ρ) (A B : (O ⧸ I) → ℂ) :
    ‖∑ j, ∑ k, A j * B k * ρ (rep I (j*k))‖^2 ≤
      (∑ j, ‖A j‖^2) * (I.absNorm * ∑ k, ‖B k‖^2) := by
  have ht : ∀ j, ∑ k, A j * B k * ρ (rep I (j*k)) = A j * fiberFourier B (row ρ I h j) := by
    intro j
    rw [fiberFourier,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
  simp_rw [ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← fiber_fourier_parseval B, Fintype.expect_eq_sum_div_card,
    ←cardinal I, ← AddChar.card_eq (α:=O ⧸ I),mul_div_cancel₀ _ (by positivity)]
  rw [← sum_image (f:=fun χ => ‖fiberFourier B χ‖^2) (injective he h).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma total_sq (h : ∀ j, ‖A j‖ ≤ R) : ∑ j, ‖A j‖^2 ≤ I.absNorm * R^2 := by
  refine (sum_le_card_nsmul _ _ _ fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans ?_
  rw [nsmul_eq_mul,card_univ,cardinal]

end
end Sixteen.Front.Arcs

end
