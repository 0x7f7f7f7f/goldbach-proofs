import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ConductorBounds
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MetricFacts
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SmallConductors
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! A centered local Ramanujan factor has mean zero. For a product of at
least two factors one can keep any two participating positions and use
the unit bound on all the rest. This gives a second reciprocal power
unless two shifts agree modulo the chosen prime. -/

noncomputable section
open Finset NumberField CMGold
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply

abbrev Corners := Fin 4 → Quad
abbrev Pattern := Fin 4 → Factors

def coin (v : Corners) (p : Ideal O) : ℝ :=
  if coincident v p then 1/(p.absNorm:ℝ) else 0

def primeRisk (v : Corners) (p : Ideal O) : ℝ :=
  4 * (1 / (p.absNorm:ℝ)^2 + coin v p)

def point (v : Corners) (p : Ideal O) (i : Fin 4) (g : O ⧸ p) : ℝ :=
  if g = -shiftResidue p (v i) then 1 else 0

def atom (v : Corners) (p : Ideal O) (i : Fin 4) (g : O ⧸ p) : ℝ :=
  point v p i g - 1 / (p.absNorm:ℝ)

def spots (q : Pattern) (p : Ideal O) := univ.filter fun i => p ∈ q i

def localTest (v : Corners) (q : Pattern) (p : Ideal O) (g : O ⧸ p) : ℝ :=
  ∏ i ∈ spots q p, atom v p i g

variable {v : Corners} {q : Pattern} {p : Ideal O} {i j : Fin 4}

lemma coin_nonneg (v : Corners) (p : Ideal O) : 0 ≤ coin v p := by
  unfold coin
  split <;> positivity

lemma primeRisk_nonneg (v : Corners) (p : Ideal O) : 0 ≤ primeRisk v p := by
  have := coin_nonneg v p
  unfold primeRisk
  positivity

lemma primeRisk_bound (v : Corners) (hp : Prime p) :
    primeRisk v p ≤ 8 / (p.absNorm:ℝ) := by
  have h : (1:ℝ) ≤ p.absNorm := by exact_mod_cast absNorm_pos hp.ne_zero
  have h' := one_div_le_one_div_of_le (zero_lt_one.trans_le h) (le_self_pow₀ h (by decide : 2≠0))
  have hc : coin v p ≤ 1/(p.absNorm:ℝ) := by unfold coin; split <;> first | rfl | positivity
  unfold primeRisk
  linarith [show 8/(p.absNorm:ℝ) = 8 * (1/(p.absNorm:ℝ)) by ring]

lemma point_nonneg (v : Corners) (p : Ideal O) (i : Fin 4) (g : O ⧸ p) :
    0 ≤ point v p i g := by unfold point; split <;> norm_num

lemma atom_bound (v : Corners) (hp : Prime p) (i : Fin 4) (g : O ⧸ p) :
    |atom v p i g| ≤ 1 := by
  have h : (1:ℝ) ≤ p.absNorm := by exact_mod_cast absNorm_pos hp.ne_zero
  have hb := one_div_le_one_div_of_le zero_lt_one h
  rw [atom,abs_le,point]
  split <;> constructor <;> linarith [show (0:ℝ) ≤ 1/p.absNorm by positivity]

lemma atom_bound_point (v : Corners) (p : Ideal O) (i : Fin 4) (g : O ⧸ p) :
    |atom v p i g| ≤ point v p i g + 1 / (p.absNorm:ℝ) := by
  rw [atom,abs_le]
  constructor <;> linarith [point_nonneg v p i g,show (0:ℝ) ≤ 1/p.absNorm by positivity]

lemma localTest_bound (v : Corners) (q : Pattern) (hp : Prime p) (g : O ⧸ p) :
    |localTest v q p g| ≤ 1 := by
  rw [localTest,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => atom_bound _ hp _ _

lemma pair_bound (v : Corners) (hp : Prime p) (hi : i ∈ spots q p) (hj : j ∈ spots q p)
    (hne : i ≠ j) (g : O ⧸ p) : |localTest v q p g| ≤
    (point v p i g + 1 / (p.absNorm:ℝ)) * (point v p j g + 1 / (p.absNorm:ℝ)) := by
  have hs : ({i,j}:Finset (Fin 4)) ⊆ spots q p :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  rw [localTest,abs_prod]
  refine (prod_le_prod_of_subset_of_le_one₀ hs (fun _ _ => abs_nonneg _)
    (fun _ _ _ => atom_bound _ hp _ _)).trans ?_
  rw [prod_pair hne]
  exact mul_le_mul (atom_bound_point _ _ _ _) (atom_bound_point _ _ _ _)
    (abs_nonneg _) (add_nonneg (point_nonneg _ _ _ _) (by positivity))

section LocalExpect

variable [Fintype (O ⧸ p)]

lemma point_expect (v : Corners) (i : Fin 4) :
    (𝔼 g : O ⧸ p, point v p i g) = 1 / (p.absNorm:ℝ) := by
  have hc : Fintype.card (O ⧸ p) = p.absNorm :=
    Nat.card_eq_fintype_card.symm.trans (Ideal.absNorm_eq_natCard p).symm
  simp [expect_eq_sum_div_card,point,hc]

lemma atom_expect (v : Corners) (i : Fin 4) :
    (𝔼 g : O ⧸ p, atom v p i g) = 0 := by
  simp only [atom,expect_sub_distrib,point_expect,Fintype.expect_const,sub_self]

lemma point_joint (v : Corners) (hne : i ≠ j) :
    (𝔼 g : O ⧸ p, point v p i g * point v p j g) ≤ coin v p := by
  by_cases hc : coincident v p
  · rw [coin,ite_eq_left hc,← point_expect v i]
    refine expect_le_expect fun g _ => ?_
    exact mul_le_of_le_one_right (point_nonneg _ _ _ _) (by unfold point; split <;> norm_num)
  · have he : -shiftResidue p (v i) ≠ -shiftResidue p (v j) :=
      fun h => hne (not_not.mp hc (neg_inj.mp h))
    rw [coin,ite_eq_right hc]
    apply le_of_eq
    refine expect_eq_zero fun g _ => ?_
    unfold point
    split
    · rename_i h
      rw [ite_eq_right (fun hh => he (h.symm.trans hh)),mul_zero]
    rw [zero_mul]

lemma test_expect (v : Corners) (hp : Prime p) (hs : (spots q p).Nonempty) :
    |𝔼 g : O ⧸ p, localTest v q p g| ≤ primeRisk v p := by
  obtain ⟨i,hi⟩ := hs
  by_cases hh : ∀ j ∈ spots q p, i = j
  · have he : spots q p = {i} := Subset.antisymm
      (fun j h => mem_singleton.mpr (hh j h).symm) (singleton_subset_iff.mpr hi)
    simpa only [localTest,he,prod_singleton,atom_expect,abs_zero] using primeRisk_nonneg v p
  push Not at hh
  obtain ⟨j,hj,hne⟩ := hh
  refine (abs_expect_le _ _).trans ((expect_le_expect fun g _ =>
    pair_bound v hp hi hj hne g).trans ?_)
  simp_rw [add_mul,mul_add,expect_add_distrib,Fintype.expect_const,← expect_mul,
    ← mul_expect,point_expect]
  have h := point_joint (p:=p) v hne
  unfold primeRisk
  linarith [coin_nonneg v p,show (0:ℝ) ≤ 1/(p.absNorm:ℝ)^2 by positivity,
    show (1/(p.absNorm:ℝ))*(1/p.absNorm)=1/(p.absNorm:ℝ)^2 by ring]

end LocalExpect

def poles (q : Pattern) : Factors := univ.biUnion q

lemma poles_spots : p ∈ poles q ↔ (spots q p).Nonempty := by
  simp only [poles,spots,mem_biUnion,Finset.Nonempty,mem_filter]

lemma sub_poles (q : Pattern) (i : Fin 4) : q i ⊆ poles q :=
  subset_biUnion_of_mem _ (mem_univ i)

lemma poles_subset {P : Factors} (hq : ∀ i, q i ⊆ P) : poles q ⊆ P :=
  biUnion_subset.mpr fun i _ => hq i

lemma poles_period (hp : ∀ p ∈ poles q, Prime p)
    {D : ℕ} (hd : ∀ i, period (q i) ≤ D) : period (poles q) ≤ D^4 := by
  have hh (I : Finset (Fin 4)) : period (I.biUnion q) ≤ D ^ I.card := by
    induction I using Finset.induction_on with
    | empty => simp [period]
    | @insert i I hi ih =>
      rw [biUnion_insert,card_insert_of_notMem hi,pow_succ']
      exact (period_union_le hp (sub_poles q i)).trans (Nat.mul_le_mul (hd i) ih)
  simpa [poles] using hh univ

def test (v : Corners) (q : Pattern) (g : Residues (poles q)) : ℝ :=
  ∏ p : poles q, localTest v q p.val (g p)

lemma test_bound (v : Corners) (hp : ∀ p ∈ poles q, Prime p) (g : Residues (poles q)) :
    |test v q g| ≤ 1 := by
  rw [test,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ =>
    localTest_bound _ _ (hp _ p.property) _

lemma test_mean (v : Corners) (hp : ∀ p ∈ poles q, Prime p)
    [∀ p : poles q, Fintype (O ⧸ p.val)] :
    |𝔼 g : Residues (poles q), test v q g| ≤ ∏ p ∈ poles q, primeRisk v p := by
  unfold test
  rw [expect_pi_mul (fun p : poles q => localTest v q p.val),abs_prod,
    ← prod_attach (poles q) (primeRisk v)]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ =>
    test_expect v (hp _ p.property) (poles_spots.mp p.property)

lemma atom_at (v : Corners) (i : Fin 4) (z : Quad) (hprime : Prime p) :
    atom v p i (shiftResidue p z) =
      ((if ofQuad (z+v i) ∈ p then (p.absNorm:ℝ) else 0) - 1) / p.absNorm := by
  have he : shiftResidue p z = -shiftResidue p (v i) ↔ ofQuad (z+v i) ∈ p := by
    rw [eq_neg_iff_add_eq_zero,shiftResidue,shiftResidue,← map_add,← map_add,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [atom,point,he,sub_div]
  split
  · have hp : (p.absNorm:ℝ) ≠ 0 := by exact_mod_cast (absNorm_pos hprime.ne_zero).ne'
    rw [div_self hp]
  rw [zero_div]

def ramShift (v : Corners) (q : Pattern) (z : Quad) : ℝ :=
  ∏ i, ramValue (q i) (ofQuad (z+v i)) / (period (q i):ℝ)

lemma test_at (v : Corners) (hp : ∀ p ∈ poles q, Prime p) (z : Quad) :
    test v q (reduce (poles q) z) = ramShift v q z := by
  have he : test v q (reduce (poles q) z) =
      ∏ p ∈ poles q, localTest v q p (shiftResidue p z) :=
    prod_attach _ (fun p => localTest v q p (shiftResidue p z))
  rw [he]
  simp only [localTest,spots,prod_filter]
  rw [Finset.prod_comm,ramShift]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_ite_mem,inter_eq_right.mpr (sub_poles q i),ramValue,period,Nat.cast_prod,
    ← prod_div_distrib]
  exact prod_congr rfl fun p h => atom_at v i z (hp _ (sub_poles q i h))

def boxBoundary (T : ℕ) (M : Level) (D : ℕ) : ℝ := 16*(6*(T:ℝ)+1)^3 * (idx M:ℝ) * (D:ℝ)^4

theorem ramShift_bound (v : Corners) {M : Level} {D : ℕ} (hm : 0 < M) (T : ℕ) (x : O)
    (hp : ∀ p ∈ poles q, Prime p) (ho : ∀ p ∈ poles q, ¬p ∣ modulus M)
    (hd : ∀ i, period (q i) ≤ D) :
    |∑ z ∈ classBox (3*T) M x, ramShift v q z| ≤
      volume T / (idx M:ℝ) * (∏ p ∈ poles q, primeRisk v p) + boxBoundary T M D := by
  let _ : ∀ p : poles q, Fintype (O ⧸ p.val) := residueFintype hp
  have hb := class_box_crt hm hp ho (3*T) x (test v q) (test_bound v hp)
  simp_rw [test_at v hp] at hb
  push_cast at hb
  rw [show (2:ℝ)*(3*T)+1 = 6*T+1 by ring,mul_one] at hb
  have hn : ((period (poles q)):ℝ) ≤ (D:ℝ)^4 := by exact_mod_cast poles_period hp hd
  have htri (a b : ℝ) : |a| ≤ |b| + |a-b| := by simpa using abs_add_le b (a-b)
  refine (htri _ ((6*(T:ℝ)+1)^4 / (idx M:ℝ) * (𝔼 g, test v q g))).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (6*(T:ℝ)+1)^4 / (idx M:ℝ) by positivity)]
  refine add_le_add (mul_le_mul_of_nonneg_left (test_mean v hp) (by positivity)) (hb.trans ?_)
  rw [boxBoundary,← mul_assoc]
  gcongr

end Quartic5.Band

end
end

section

/-! Four arbitrary conductors may be collected by their union. For a fixed
union R there are at most 16^|R| ordered patterns. Marking one prime of
R in the new range gives a first moment against a finite Euler product. -/

noncomputable section
open Finset NumberField CMGold
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply

def patterns (S : Finset Factors) : Finset Pattern :=
  Fintype.piFinset (fun _ : Fin 4 => S)

def charge (c : Factors → ℂ) (q : Pattern) : ℝ :=
  ∏ i, (‖c (q i)‖ * period (q i))

def weightedRisk (v : Corners) (C : ℝ) (p : Ideal O) : ℝ :=
  16 * C^4 * primeRisk v p

def newRisk (v : Corners) (U : Factors) : ℝ :=
  (∑ p ∈ U, 1/(p.absNorm:ℝ)^2) + ∑ p ∈ U, coin v p

variable {P U : Factors} {S : Finset Factors} {v : Corners} {q : Pattern}
  {c : Factors → ℂ} {C W : ℝ} {M : Level} {D : ℕ}

lemma charge_nonneg (c : Factors → ℂ) (q : Pattern) : 0 ≤ charge c q :=
  prod_nonneg fun i _ => by positivity

lemma charge_sum (S : Finset Factors) (c : Factors → ℂ) :
    ∑ q ∈ patterns S, charge c q = (∑ d ∈ S, ‖c d‖ * period d)^4 := by
  rw [sum_pow']
  rfl

lemma weightedRisk_nonneg (v : Corners) (C : ℝ) (p : Ideal O) :
    0 ≤ weightedRisk v C p := mul_nonneg (by positivity) (primeRisk_nonneg v p)

lemma newRisk_nonneg (v : Corners) (U : Factors) :
    0 ≤ newRisk v U := add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => coin_nonneg _ _)

lemma productCost_nonneg (P : Factors) (C : ℝ) :
    0 ≤ productCost P C := by
  unfold productCost localCost
  exact prod_nonneg fun _ _ => by positivity

lemma localCost_nonneg (C : ℝ) : 0 ≤ localCost C := by unfold localCost; positivity

lemma weightedRisk_sum (v : Corners) (C : ℝ) (U : Factors) :
    ∑ p ∈ U, weightedRisk v C p ≤ localCost C * newRisk v U := by
  rw [newRisk,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold weightedRisk primeRisk localCost
  have hn := coin_nonneg v p
  have he : 0 ≤ C^4 * (1/(p.absNorm:ℝ)^2 + coin v p) := by positivity
  linarith

lemma weightedRisk_product (v : Corners) (C : ℝ) (hp : ∀ p ∈ P, Prime p) :
    ∏ p ∈ P, (1 + weightedRisk v C p) ≤ productCost P C := by
  refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (weightedRisk_nonneg _ _ _))
    fun p h => add_le_add le_rfl ?_
  unfold weightedRisk localCost
  refine (mul_le_mul_of_nonneg_left (primeRisk_bound v (hp _ h)) (by positivity :
    0 ≤ 16 * C^4)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ C^4 by positivity])
    (Nat.cast_nonneg _)

lemma marked_at (w : Ideal O → ℝ) (hw : ∀ p, 0 ≤ w p) (p : Ideal O) (P : Factors) :
    (∑ R ∈ P.powerset, if p ∈ R then (∏ r ∈ R, w r) else 0) ≤
      w p * ∏ r ∈ P, (1+w r) := by
  rw [← sum_filter,prod_one_add,mul_sum]
  refine sum_le_sum_of_injOn (fun R => R.erase p) ?_ ?_ ?_ ?_
  · intro R hR S hS he
    have hr := (mem_filter.mp hR).2
    have hs := (mem_filter.mp hS).2
    exact (insert_erase hr).symm.trans ((congrArg (insert p) he).trans (insert_erase hs))
  · intro R hR
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hR
    exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp hQ).1))
  · intro R hR
    exact le_of_eq (mul_prod_erase _ w (mem_filter.mp hR).2).symm
  exact fun R _ _ => mul_nonneg (hw p) (prod_nonneg fun _ _ => hw _)

lemma marked_unions (w : Ideal O → ℝ) (hw : ∀ p, 0 ≤ w p) (P U : Factors) :
    (∑ R ∈ P.powerset with (R ∩ U).Nonempty, ∏ r ∈ R, w r) ≤
      (∏ r ∈ P, (1+w r)) * ∑ p ∈ U, w p := by
  have hh (R : Factors) (hR : R ∈ P.powerset.filter fun R => (R ∩ U).Nonempty) :
      ∏ r ∈ R, w r ≤ ∑ p ∈ U, if p ∈ R then (∏ r ∈ R, w r) else 0 := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hR).2
    obtain ⟨hr,hu⟩ := mem_inter.mp hp
    refine le_trans ?_ (single_le_sum (fun r _ => ?_) hu)
    · rw [ite_eq_left hr]
    split
    · exact prod_nonneg fun _ _ => hw _
    exact le_rfl
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_comm]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun R _ _ => by split; exact prod_nonneg fun _ _ => hw _; exact le_rfl)).trans
      (marked_at w hw p P)

lemma patterns_card (S : Finset Factors) (R : Factors) :
    ((patterns S).filter fun q => poles q = R).card ≤ 16^R.card := by
  have hs : ((patterns S).filter fun q => poles q = R) ⊆ patterns R.powerset := by
    intro q hq
    refine Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr ?_
    rw [← (mem_filter.mp hq).2]
    exact sub_poles q i
  refine (card_le_card hs).trans_eq ?_
  rw [patterns,Fintype.card_piFinset_const,card_powerset,← pow_mul,mul_comm,
    pow_mul]
  rfl

lemma charge_bound (h : Short M D P U S c C W) (hq : q ∈ patterns S) :
    charge c q ≤ W^4 * (C^4)^((poles q).card) := by
  have hc := h.base
  have hw := h.scale
  have hq' (i : Fin 4) := h.coeff _ (Fintype.mem_piFinset.mp hq i)
  have hu (i : Fin 4) : ‖c (q i)‖ * period (q i) ≤ W * C^(poles q).card :=
    (hq' i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc (card_le_card (sub_poles q i))) hw)
  refine (prod_le_prod₀ (s:=univ) (fun _ _ => by positivity) (fun i _ => hu i)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← pow_mul,mul_comm _ 4,pow_mul]

theorem pattern_majorant (h : Short M D P U S c C W) (v : Corners) :
    ∑ q ∈ patterns S, charge c q * ∏ p ∈ poles q, primeRisk v p ≤
      W^4 * productCost P C * localCost C * newRisk v U := by
  let L := P.powerset.filter fun R => (R ∩ U).Nonempty
  have hL (q : Pattern) (hq : q ∈ patterns S) : poles q ∈ L := by
    have ha := Fintype.mem_piFinset.mp hq
    have hp := poles_subset (q:=q) (fun i => h.sub _ (ha i))
    refine mem_filter.mpr ⟨mem_powerset.mpr hp,?_⟩
    obtain ⟨p,hp'⟩ := h.new _ (ha 0)
    obtain ⟨hr,hu⟩ := mem_inter.mp hp'
    exact ⟨p,mem_inter.mpr ⟨sub_poles q 0 hr,hu⟩⟩
  have hR (R : Factors) :
      (∑ q ∈ patterns S with poles q = R, charge c q * ∏ p ∈ poles q, primeRisk v p) ≤
        W^4 * ∏ p ∈ R, weightedRisk v C p := by
    have hq (q : Pattern) (hq : q ∈ (patterns S).filter fun q => poles q = R) :
        charge c q * (∏ p ∈ poles q, primeRisk v p) ≤
        (W^4 * (C^4)^R.card) * ∏ p ∈ R, primeRisk v p := by
      obtain ⟨ha,rfl⟩ := mem_filter.mp hq
      exact mul_le_mul_of_nonneg_right (charge_bound h ha)
        (prod_nonneg fun p _ => primeRisk_nonneg _ _)
    refine (sum_le_sum hq).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hs : (((patterns S).filter fun q => poles q = R).card:ℝ) ≤ (16:ℝ)^R.card :=
      by exact_mod_cast patterns_card S R
    refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (by positivity)
      (prod_nonneg fun p _ => primeRisk_nonneg _ _))).trans_eq ?_
    simp only [weightedRisk,prod_mul_distrib,prod_const]
    ring
  rw [← sum_fiberwise_of_maps_to (g:=poles) hL]
  refine (sum_le_sum fun R _ => hR R).trans ?_
  rw [← mul_sum,mul_assoc _ (localCost C),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (marked_unions _ (weightedRisk_nonneg v C) P U).trans ?_
  exact mul_le_mul (weightedRisk_product v C h.prime) (weightedRisk_sum v C U)
    (sum_nonneg fun _ _ => weightedRisk_nonneg _ _ _) (productCost_nonneg _ _)

def blockPrice (T : ℕ) (M : Level) (D : ℕ) (P U : Factors) (S : Finset Factors) (c : Factors → ℂ)
    (C W : ℝ) (v : Corners) : ℝ :=
  volume T / (idx M:ℝ) * (W^4 * productCost P C * localCost C * newRisk v U) +
    boxBoundary T M D * (∑ q ∈ S, ‖c q‖ * period q)^4

theorem pattern_sum (h : Short M D P U S c C W) (hm : 0 < M) (T : ℕ) (x : O)
    (v : Corners) :
    (∑ q ∈ patterns S, charge c q * |∑ z ∈ classBox (3*T) M x, ramShift v q z|) ≤
      blockPrice T M D P U S c C W v := by
  have hq (q : Pattern) (hq : q ∈ patterns S) :
      charge c q * |∑ z ∈ classBox (3*T) M x, ramShift v q z| ≤
        volume T / (idx M:ℝ) * (charge c q * ∏ p ∈ poles q, primeRisk v p) +
        boxBoundary T M D * charge c q := by
    have ha := Fintype.mem_piFinset.mp hq
    have hp := poles_subset (q:=q) (fun i => h.sub _ (ha i))
    have he := ramShift_bound (q:=q) v hm T x (fun p h' => h.prime _ (hp h'))
      (fun p h' => h.away _ (hp h')) (fun i => h.size _ (ha i))
    refine (mul_le_mul_of_nonneg_left he (charge_nonneg _ _)).trans_eq ?_
    ring
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,charge_sum,blockPrice]
  exact add_le_add (mul_le_mul_of_nonneg_left (pattern_majorant h v)
    (div_nonneg (volume_pos T).le (by positivity))) le_rfl

end Quartic5.Band

end
end

section

/-! The six unordered pairs of corners give two copies of each axial
displacement and two diagonal displacements. Conditioning on three
points also covers the event of an exact equality of two corners. -/

noncomputable section
open Finset NumberField CMGold
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge

def square (x y z w : Quad) : Corners := ![x+z, y+z, x+w, y+w]

def alarm (p : Ideal O) (y : Quad) : ℝ :=
  if ofQuad y ∈ p then 1/(p.absNorm:ℝ) else 0

lemma alarm_nonneg (p : Ideal O) (y : Quad) : 0 ≤ alarm p y := by
  unfold alarm
  split <;> positivity

lemma alarm_pair (p : Ideal O) {x y : Quad} (h : shiftResidue p x = shiftResidue p y) :
    alarm p (x-y) = 1 / (p.absNorm:ℝ) := by
  unfold alarm
  exact ite_eq_left (by rwa [map_sub,← Ideal.Quotient.eq])

lemma square_coin (p : Ideal O) (v : Corners) :
    coin v p ≤ alarm p (v 0-v 1) + alarm p (v 0-v 2) + alarm p (v 0-v 3) +
      alarm p (v 1-v 2) + alarm p (v 1-v 3) + alarm p (v 2-v 3) := by
  have h0 := alarm_nonneg p (v 0-v 1)
  have h1 := alarm_nonneg p (v 0-v 2)
  have h2 := alarm_nonneg p (v 0-v 3)
  have h3 := alarm_nonneg p (v 1-v 2)
  have h4 := alarm_nonneg p (v 1-v 3)
  have h5 := alarm_nonneg p (v 2-v 3)
  unfold coin
  split
  · rename_i h
    have hx : shiftResidue p (v 0) = shiftResidue p (v 1) ∨
        shiftResidue p (v 0) = shiftResidue p (v 2) ∨
        shiftResidue p (v 0) = shiftResidue p (v 3) ∨
        shiftResidue p (v 1) = shiftResidue p (v 2) ∨
        shiftResidue p (v 1) = shiftResidue p (v 3) ∨
        shiftResidue p (v 2) = shiftResidue p (v 3) := by
      by_contra! hn
      apply h
      intro i j he
      fin_cases i <;> fin_cases j <;> first | rfl | grind
    rcases hx with hx|hx|hx|hx|hx|hx <;> linarith [alarm_pair p hx]
  linarith

lemma square_hit (U : Factors) (x y z w : Quad) :
    (∑ p ∈ U, coin (square x y z w) p) ≤
      hit U (x-y) + hit U (z-w) + hit U (x-(y+w-z)) +
      hit U (x-(y+z-w)) + hit U (z-w) + hit U (x-y) := by
  refine (sum_le_sum (s:=U) fun p _ => square_coin p (square x y z w)).trans_eq ?_
  simp only [sum_add_distrib,square,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,alarm]
  change hit U (x+z-(y+z)) + hit U (x+z-(x+w)) + hit U (x+z-(y+w)) +
    hit U (y+z-(x+w)) + hit U (y+z-(y+w)) + hit U (x+w-(y+w)) = _
  rw [show x+z-(y+z) = x-y by abel,show x+z-(x+w) = z-w by abel,
    show x+z-(y+w) = x-(y+w-z) by abel,show y+z-(x+w) = -(x-(y+z-w)) by abel,
    hit_neg,show y+z-(y+w) = z-w by abel,show x+w-(y+w) = x-y by abel]

variable {N : ℕ} {M : Level} {T D : ℕ} {P U : Factors} {S : Finset Factors} {c : Factors → ℂ}
  {A B : Finset (Grid N)} {a b : Grid N → Quad} {C W δ : ℝ}

lemma square_fixed (ha : A.Nonempty) (hA : Bias U T A a δ)
    {y z w : Quad} (hy : ‖y‖ ≤ (T:ℝ)) (hz : ‖z‖ ≤ (T:ℝ)) (hw : ‖w‖ ≤ (T:ℝ)) :
    (𝔼 i ∈ A, ∑ p ∈ U, coin (square (a i) y z w) p) ≤ 4*δ + 2*hit U (z-w) := by
  have h1 := hA y (by linarith [norm_nonneg y])
  have h2 := hA (y+w-z) ((norm_sub_le _ _).trans (by linarith [norm_add_le y w]))
  have h3 := hA (y+z-w) ((norm_sub_le _ _).trans (by linarith [norm_add_le y z]))
  refine (expect_le_expect fun i _ => square_hit U (a i) y z w).trans ?_
  simp only [expect_add_distrib,expect_const ha]
  linarith

lemma square_average (h₁ : A.Nonempty) (h₂ : B.Nonempty)
    (ha : Lift T A a) (hb : Lift T B b) (hA : Bias U T A a δ) (hB : Bias U T B b δ) :
    (𝔼 i ∈ A, 𝔼 l ∈ A, 𝔼 j ∈ B, 𝔼 k ∈ B, ∑ p ∈ U,
      coin (square (a i) (a l) (b j) (b k)) p) ≤ 6*δ := by
  rw [expect_comm]
  apply expect_le h₁
  intro l hl
  rw [expect_comm]
  apply expect_le h₂
  intro j hj
  rw [expect_comm]
  refine (expect_le_expect fun k hk => square_fixed h₁ hA (ha l hl).2
      (hb j hj).2 (hb k hk).2).trans ?_
  have hh := hB (b j) (by linarith [(hb j hj).2,norm_nonneg (b j)])
  have he (k : Grid N) : hit U (b j-b k) = hit U (b k-b j) := by
    rw [← hit_neg U (b j-b k),neg_sub]
  simp only [he,expect_add_distrib,expect_const h₂,← mul_expect]
  linarith

lemma block_average (h₁ : A.Nonempty) (h₂ : B.Nonempty)
    (ha : Lift T A a) (hb : Lift T B b) (hA : Bias U T A a δ) (hB : Bias U T B b δ)
    (M : Level) (D : ℕ) (P : Factors) (S : Finset Factors) (c : Factors → ℂ) (C W : ℝ) :
    (𝔼 i ∈ A, 𝔼 l ∈ A, 𝔼 j ∈ B, 𝔼 k ∈ B,
      blockPrice T M D P U S c C W (square (a i) (a l) (b j) (b k))) ≤
      shortPrice T M D P U S c C W δ := by
  have hn := productCost_nonneg P C
  have hl := localCost_nonneg C
  have hh := square_average h₁ h₂ ha hb hA hB
  simp only [blockPrice,newRisk,expect_add_distrib,expect_const h₁,expect_const h₂,
    ← mul_expect,volume,boxBoundary,shortPrice]
  gcongr

lemma shortPrice_nonneg {δ : ℝ} (T : ℕ) (M : Level) (D : ℕ) (P U : Factors) (S : Finset Factors)
    (c : Factors → ℂ) (C W : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ shortPrice T M D P U S c C W δ := by
  have hn := productCost_nonneg P C
  have hl := localCost_nonneg C
  unfold shortPrice
  positivity

end Quartic5.Band

end
end

section

/-! The actual four-corner estimate in a single residue class. The two
conjugated coefficients are retained through the expansion. The absolute
value is taken only after summing the four factors over the class box. -/

noncomputable section
open Finset NumberField
open scoped Classical BigOperators ComplexConjugate

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge

def ink (c : Factors → ℂ) (i : Fin 4) (q : Factors) : ℂ :=
  if i = 0 ∨ i = 3 then c q else conj (c q)

def label (c : Factors → ℂ) (q : Pattern) : ℂ :=
  ∏ i, ink c i (q i) * period (q i)

def painted (S : Finset Factors) (c : Factors → ℂ) (v : Corners) (z : Quad) : ℂ :=
  ∏ i, ∑ q ∈ S, ink c i q * ramValue q (ofQuad (z+v i))

variable {N : ℕ} {M : Level} {T D : ℕ} [NeZero N] {P U : Factors} {S : Finset Factors}
  {c : Factors → ℂ} {C W δ : ℝ} {A B : Finset (Grid N)} {a b : Grid N → Quad}
  {K F G β γ : Grid N → ℂ}

lemma label_norm (c : Factors → ℂ) (q : Pattern) : ‖label c q‖ = charge c q := by
  rw [label,Quartic5.metric_prod,charge]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_mul,Complex.norm_natCast,ink]
  split <;> simp

lemma painted_eq (hs : Short M D P U S c C W) (v : Corners) (z : Quad) :
    painted S c v z = ∑ q ∈ patterns S, label c q * (ramShift v q z:ℂ) := by
  unfold painted
  rw [prod_univ_sum (fun _ : Fin 4 => S)]
  refine sum_congr rfl fun q hq => ?_
  rw [label,ramShift,Complex.ofReal_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hp := period_pos (A:=q i)
    (fun p h => hs.prime _ (hs.sub _ (Fintype.mem_piFinset.mp hq i) h))
  have hn : (period (q i):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.ofReal_div,Complex.ofReal_natCast,mul_assoc,mul_div_cancel₀ _ hn]

lemma painted_sum (hs : Short M D P U S c C W) (hm : 0 < M) (T : ℕ) (x : O)
    (v : Corners) :
    ‖∑ z ∈ classBox (3*T) M x, painted S c v z‖ ≤ blockPrice T M D P U S c C W v := by
  simp_rw [painted_eq hs]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (pattern_sum hs hm T x v))
  apply le_of_eq
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum,← Complex.ofReal_sum,norm_mul,label_norm,Complex.norm_real,Real.norm_eq_abs]

omit [NeZero N] in
lemma painted_at (ha : Lift T A a) (hb : Lift T B b) (hK : Matches T K S c)
    (i : Grid N) (hi : i ∈ A) (l : Grid N) (hl : l ∈ A)
    (j : Grid N) (hj : j ∈ B) (k : Grid N) (hk : k ∈ B)
    {z : Quad} (hz : ‖z‖ ≤ 3*(T:ℝ)) :
    Rect.translates K (Edge.reduce N z) i j * conj (Rect.translates K (Edge.reduce N z) l j) *
      conj (Rect.translates K (Edge.reduce N z) i k) * Rect.translates K (Edge.reduce N z) l k =
      painted S c (square (a i) (a l) (b j) (b k)) z := by
  have he (r : Grid N) (hr : r ∈ A) (s : Grid N) (hs : s ∈ B) :
      Rect.translates K (Edge.reduce N z) r s =
        ∑ q ∈ S, c q * ramValue q (ofQuad (z+(a r+b s))) := by
    rw [← hK _ (box_mem.mpr ((norm_add_le _ _).trans
      (by linarith [(ha r hr).2,(hb s hs).2,norm_add_le (a r) (b s)]))),
      Rect.translates,map_add,map_add,(ha r hr).1,(hb s hs).1,add_assoc]
  rw [he i hi j hj,he l hl j hj,he i hi k hk,he l hl k hk,painted,Fin.prod_univ_four]
  simp [ink,square,map_sum,map_mul,Complex.conj_ofReal]

omit [NeZero N] in
lemma sum_cell (x : O) (hN : 32*T < N) (f : Grid N → ℂ) :
    ∑ z ∈ cell N M T x, f z = ∑ z ∈ classBox (3*T) M x, f (Edge.reduce N z) := by
  rw [cell,sum_image]
  intro y hy z hz he
  have ha := box_mem.mp (mem_filter.mp hy).1
  have hb := box_mem.mp (mem_filter.mp hz).1
  push_cast at ha hb
  exact (lift_unique hN (x:=y) (y:=z) (by linarith [norm_nonneg y])
    (by linarith [norm_nonneg z])).mp he

omit [NeZero N] in
lemma block_bound (x : O) (hM : 0 < M) (hN : 32*T < N)
    (ha : Lift T A a) (hb : Lift T B b) (hK : Matches T K S c)
    (hs : Short M D P U S c C W) (i : Grid N) (hi : i ∈ A) (l : Grid N) (hl : l ∈ A)
    (j : Grid N) (hj : j ∈ B) (k : Grid N) (hk : k ∈ B) :
    ‖∑ z ∈ cell N M T x, Rect.translates K z i j * conj (Rect.translates K z l j) *
      conj (Rect.translates K z i k) * Rect.translates K z l k‖ ≤
      blockPrice T M D P U S c C W (square (a i) (a l) (b j) (b k)) := by
  rw [sum_cell x hN]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (painted_sum hs hM T x _)
  intro z hz
  have hz' := box_mem.mp (mem_filter.mp hz).1
  push_cast at hz'
  exact painted_at ha hb hK i hi l hl j hj k hk hz'

omit [NeZero N] in
theorem short_bound (x : O) (hM : 0 < M) (_hT : 0 < T) (hN : 32*T < N)
    (ha : Lift T A a) (hb : Lift T B b) (hK : Matches T K S c)
    (hs : Short M D P U S c C W) (hδ : 0 ≤ δ) (hA : Bias U T A a δ) (hB : Bias U T B b δ) :
    ∑ z ∈ cell N M T x, Rect.rect A B (Rect.translates K z) ≤
      shortPrice T M D P U S c C W δ := by
  rcases A.eq_empty_or_nonempty with h₁|h₁
  · simpa [h₁,Rect.rect] using shortPrice_nonneg T M D P U S c C W hδ
  rcases B.eq_empty_or_nonempty with h₂|h₂
  · simpa [h₂,Rect.rect] using shortPrice_nonneg T M D P U S c C W hδ
  have hn : 0 ≤ ∑ z ∈ cell N M T x, Rect.rect A B (Rect.translates K z) :=
    sum_nonneg fun _ _ => Rect.rect_nonneg _ _ _
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real]
  simp only [Complex.ofReal_sum,Rect.rect_eq,← expect_sum_comm]
  refine le_trans ?_ (block_average h₁ h₂ ha hb hA hB M D P S c C W)
  refine (Rect.avg_triangle _ _).trans (expect_le_expect fun i hi => ?_)
  refine (Rect.avg_triangle _ _).trans (expect_le_expect fun l hl => ?_)
  refine (Rect.avg_triangle _ _).trans (expect_le_expect fun j hj => ?_)
  exact (Rect.avg_triangle _ _).trans (expect_le_expect fun k hk =>
    block_bound x hM hN ha hb hK hs i hi l hl j hj k hk)

omit [NeZero N] in
lemma in_cell (x : O) (ha : Lift T A a)
    (h0 : ∀ i ∈ A, ofQuad (a i) ∈ modulus M)
    (hg : ∀ u, G u ≠ 0 → ∃ y ∈ classBox (2*T) M x, Edge.reduce N y = u)
    {i : Grid N} (hi : i ∈ A) {z : Grid N} (hne : G (z+i) ≠ 0) :
    z ∈ cell N M T x := by
  obtain ⟨y,hy,he⟩ := hg _ hne
  obtain ⟨hn,hc⟩ := mem_filter.mp hy
  refine mem_image.mpr ⟨y-a i,mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · rw [box_mem] at hn ⊢
    push_cast at hn ⊢
    exact (norm_sub_le _ _).trans (by linarith [(ha i hi).2])
  · rw [map_sub,sub_right_comm]
    exact (modulus M).sub_mem hc (h0 i hi)
  rw [map_sub,he,(ha i hi).1,add_sub_cancel_right]

theorem short_shifted (x : O) (hM : 0 < M) (hT : 0 < T) (hN : 32*T < N)
    (ha : Lift T A a) (hb : Lift T B b) (hK : Matches T K S c)
    (hs : Short M D P U S c C W) (hδ : 0 ≤ δ) (hA : Bias U T A a δ) (hB : Bias U T B b δ)
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1)
    (h0 : ∀ i ∈ A, ofQuad (a i) ∈ modulus M)
    (hg : ∀ u, G u ≠ 0 → ∃ y ∈ classBox (2*T) M x, Edge.reduce N y = u) :
    ‖∑ u, K u * Rect.shifted A β F u * Rect.shifted B γ G u‖^4 ≤
      (∑ u, ‖G u‖^4) * (∑ u, ‖F u‖^4) *
        ((cell N M T x).card * shortPrice T M D P U S c C W δ) := by
  have hL (z : Grid N) (hz : z ∉ cell N M T x) (i : Grid N) (hi : i ∈ A)
      (j : Grid N) (_ : j ∈ B) : K (z+i+j) * G (z+i) * F (z+j) = 0 := by
    have he : G (z+i) = 0 := by
      by_contra hne
      exact hz (in_cell x ha h0 hg hi hne)
    simp [he]
  refine (Rect.shifted_bound A B (cell N M T x) K β γ F G hβ hγ hL).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (short_bound x hM hT hN ha hb hK hs hδ hA hB) (Nat.cast_nonneg _)) (by positivity)

end Quartic5.Band

end
end

section

/-! Prices for one dyadic piece. A single large parameter E absorbs
the coefficient loss, the divisor bound, and all absolute constants.
The estimates leave five powers of E before recombination. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge

structure Slack (E : ℝ) : Prop where
  small : 2401 ≤ E
  packing : 8 * packingConstant ≤ E

structure Room (E A B D : ℝ) : Prop where
  left : E^40 ≤ A
  right : E^40 ≤ B
  lower : E^40 ≤ D
  upper : E^80 * D^2 ≤ A*B

variable {E A B Q : ℝ} {T D : ℕ} {P : Factors}

lemma Slack.one (h : Slack E) : 1 ≤ E := by linarith [h.small]

lemma Slack.pos (h : Slack E) : 0 < E := zero_lt_one.trans_le h.one

lemma Room.symm (h : Room E A B Q) : Room E B A Q :=
  ⟨h.right,h.left,h.lower,h.upper.trans_eq (mul_comm A B)⟩

lemma Room.right_bound (h : Room E A B Q) (hs : Slack E) (hab : A ≤ B) :
    E^40 * Q ≤ B := by
  have ha : 0 ≤ A := (pow_nonneg hs.pos.le _).trans h.left
  have hb := ha.trans hab
  have hq : (E^40 * Q)^2 ≤ B^2 := calc
    _ = E^80 * Q^2 := by rw [mul_pow,← pow_mul]
    _ ≤ A * B := h.upper
    _ ≤ B^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hab hb
  exact le_of_sq_le_sq hq hb

lemma Room.product_bound (h : Room E A B Q) (hs : Slack E) (hab : A ≤ B) :
    (Q/A + 1) * (Q^2/B + 1) ≤ Q * (4/E^40) := by
  have he := hs.pos
  have ha : 0 < A := (pow_pos he _).trans_le h.left
  have hb : 0 < B := ha.trans_le hab
  have hq : 0 < Q := (pow_pos he _).trans_le h.lower
  have h₀ : Q^2 / (A*B) ≤ 1/E^40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs.one (by decide : 40 ≤ 80)) (sq_nonneg Q)).trans h.upper
  have h₁ := one_div_le_one_div_of_le (pow_pos he _) h.left
  have h₂ : Q/B ≤ 1/E^40 := by
    rw [div_le_div_iff₀ hb (by positivity),one_mul,mul_comm]
    exact h.right_bound hs hab
  have h₃ := one_div_le_one_div_of_le (pow_pos he _) h.lower
  calc
    _ = Q * (Q^2/(A*B) + 1/A + Q/B + 1/Q) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith [show 4/E^40 = 4*(1/E^40) by ring]) hq.le

lemma Slack.volume_bound (hs : Slack E) (ht : 0 < T) :
    volume T ≤ E * (T:ℝ)^4 := by
  have h : (1:ℝ) ≤ T := by exact_mod_cast ht
  calc
    _ ≤ (7*(T:ℝ))^4 := by unfold volume; gcongr; linarith
    _ = 2401*(T:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs.small (by positivity)

def rate (E : ℝ) (D : ℕ) := 2 * E / (D:ℝ)

lemma Slack.mass_bound (hs : Slack E) (hg : growth P ≤ E) (hd : 0 < D) :
    massPrice D P (rate E D) ≤ E^4 * D := by
  have he := hs.pos
  have hq : (0:ℝ) < D := Nat.cast_pos.mpr hd
  calc
    _ ≤ 32*(2*E/(D:ℝ)) * ((D:ℝ)^2 * E) := by
      unfold massPrice rate
      gcongr
    _ = 64 * E^2 * D := by field_simp; ring
    _ ≤ E * E^2 * D := by gcongr; linarith [hs.small]
    _ ≤ _ := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs.one (by decide)) hq.le

lemma Slack.pair_bound (hs : Slack E) (hg : growth P ≤ E) (hd : 0 < D) :
    pairPrice D P (rate E D) E ≤ E^4 := by
  have he := hs.pos
  have hq : (0:ℝ) < D := Nat.cast_pos.mpr hd
  calc
    _ ≤ 32*(2*E/(D:ℝ)) * ((D:ℝ) * E * E) := by
      unfold pairPrice rate
      gcongr
    _ = 64 * E^3 := by field_simp; ring
    _ ≤ E * E^3 := by gcongr; linarith [hs.small]
    _ = _ := (pow_succ' _ _).symm

lemma Slack.scale_bound (hs : Slack E) (hd : 0 < D) {X : ℝ}
    (hx : (T:ℝ)^4 ≤ X) (hy : (D:ℝ)^2 ≤ X) :
    scalePrice T D (rate E D) ≤ E^2 * X / D := by
  have he := hs.pos
  have hq : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have hn := packingConstant_pos
  have h0 : 0 ≤ X := (sq_nonneg _).trans hy
  calc
    _ ≤ 2 * (2*E/(D:ℝ)) * packingConstant * (X+X) := by
      unfold scalePrice rate
      gcongr
    _ = (8*packingConstant) * E * X / D := by ring
    _ ≤ _ := by
      rw [sq]
      gcongr
      exact hs.packing

lemma Slack.low_bound (hs : Slack E) (hg : growth P ≤ E) {a b : ℕ}
    (h : Room E a b D) (hab : (a:ℝ) ≤ b) (hx : (D:ℝ)^2 ≤ (T:ℝ)^4) :
    bandPrice T D a b P (rate E D) E ≤ (T:ℝ)^4 / E^6 := by
  have he := hs.pos
  have hd : 0 < D := Nat.cast_pos.mp ((pow_pos he _).trans_le h.lower)
  have hq : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have hm := hs.mass_bound hg hd
  have hp := hs.pair_bound hg hd
  have hk := hs.scale_bound hd le_rfl hx
  have hw : 0 ≤ rate E D := by unfold rate; positivity
  have hn : 0 ≤ massPrice D P (rate E D) := by
    have := growth_nonneg P
    unfold massPrice
    positivity
  have hr : 0 ≤ pairPrice D P (rate E D) E := by
    have := growth_nonneg P
    unfold pairPrice
    positivity
  calc
    _ ≤ E^2 * (T:ℝ)^4 / D *
        ((E^4*D/a + E^4) * ((E^4*D)^2/b + (E^4)^2)) := by
      unfold bandPrice
      gcongr
    _ = (E^14 * (T:ℝ)^4 / D) * ((D/(a:ℝ)+1)*((D:ℝ)^2/b+1)) := by ring
    _ ≤ E^14 * (T:ℝ)^4 / D * (D * (4/E^40)) :=
      mul_le_mul_of_nonneg_left (h.product_bound hs hab) (by positivity)
    _ = 4*(T:ℝ)^4 / E^26 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (4*E^6)*(T:ℝ)^4 := by ring
        _ ≤ (E*E^6)*(T:ℝ)^4 := by gcongr; linarith [hs.small]
        _ ≤ _ := by
          rw [← pow_succ',mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (by decide))
            (by positivity)

lemma Slack.low_price (hs : Slack E) (hg : growth P ≤ E) {a b : ℕ}
    (h : Room E a b D) (hab : (a:ℝ) ≤ b) (ht : 0 < T) (hx : (D:ℝ)^2 ≤ (T:ℝ)^4) :
    volume T * bandPrice T D a b P (rate E D) E * E^5 ≤ (T:ℝ)^8 := by
  have he := hs.pos
  calc
    _ ≤ volume T * ((T:ℝ)^4 / E^6) * E^5 := by
      have hv := volume_pos T
      gcongr
      exact hs.low_bound hg h hab hx
    _ ≤ (E * (T:ℝ)^4) * ((T:ℝ)^4 / E^6) * E^5 := by
      gcongr
      exact hs.volume_bound ht
    _ = _ := by field_simp

lemma Slack.high_price (hs : Slack E) {a b : ℕ}
    (h : Room E a b D) (ht : 0 < T) (hx : (T:ℝ)^4 ≤ (D:ℝ)^2) :
    scalePrice T D (rate E D)^4 * (1/(a:ℝ))^2 * (1/(b:ℝ))^2 *
      (volume T)^2 * E^5 ≤ (T:ℝ)^8 := by
  have he := hs.pos
  have hd : 0 < D := Nat.cast_pos.mp ((pow_pos he _).trans_le h.lower)
  have hq : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have ha : (0:ℝ) < a := (pow_pos he _).trans_le h.left
  have hb : (0:ℝ) < b := (pow_pos he _).trans_le h.right
  have hk : scalePrice T D (rate E D) ≤ E^2 * D :=
    (hs.scale_bound hd hx le_rfl).trans_eq (by field_simp)
  have hn : 0 ≤ scalePrice T D (rate E D) := by
    have := packingConstant_pos
    unfold scalePrice rate
    positivity
  have hv := volume_pos T
  calc
    _ ≤ (E^2 * D)^4 * (1/(a:ℝ))^2 * (1/(b:ℝ))^2 *
        (E * (T:ℝ)^4)^2 * E^5 := by gcongr; exact hs.volume_bound ht
    _ = (E^15 * (D:ℝ)^4 / ((a:ℝ)*b)^2) * (T:ℝ)^8 := by ring
    _ ≤ 1 * (T:ℝ)^8 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_one_of_le₀ _ (by positivity)
      calc
        _ ≤ E^160 * (D:ℝ)^4 := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs.one (by decide)) (by positivity)
        _ = (E^80 * (D:ℝ)^2)^2 := by rw [mul_pow,← pow_mul,← pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h.upper 2
    _ = _ := one_mul _

end Quartic5.Band

end
end

section

/-! Uniform fourth-power estimate on either side of the square root of
the volume. The shifts are ordered only in the smaller-conductor case. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge

variable {N T D : ℕ} [NeZero N] {P : Factors} {S : Finset Factors}
  {A B : Finset (Grid N)} {a b : Grid N → Quad}
  {K F G β γ : Grid N → ℂ} {c : Factors → ℂ} {E : ℝ}

def pairing (K : Grid N → ℂ) (A B : Finset (Grid N)) (β γ F G : Grid N → ℂ) : ℂ :=
  ∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x

def budget (F G : Grid N → ℂ) (T : ℕ) : ℝ :=
  (∑ x, ‖G x‖^4) * (∑ x, ‖F x‖^4) * (T:ℝ)^8

lemma pairing_symm (K : Grid N → ℂ) (A B : Finset (Grid N)) (β γ F G : Grid N → ℂ) :
    pairing K A B β γ F G = pairing K B A γ β G F :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma budget_symm (F G : Grid N → ℂ) (T : ℕ) : budget F G T = budget G F T := by
  rw [budget,budget,mul_comm _ (∑ x, ‖F x‖^4)]

lemma budget_nonneg (F G : Grid N → ℂ) (T : ℕ) : 0 ≤ budget F G T := by
  unfold budget
  positivity

lemma fourth_cs (hf : InBox T F) :
    (∑ x, ‖F x‖^2)^2 ≤ volume T * ∑ x, ‖F x‖^4 := by
  have ho (x : Grid N) (_ : x ∈ univ) (hx : x ∉ supportBox N T) : ‖F x‖^2 = 0 := by
    by_cases h : F x = 0
    · simp [h]
    obtain ⟨y,hy,he⟩ := hf x h
    refine (hx (mem_image.mpr ⟨y,?_,he⟩)).elim
    rw [box_mem] at hy ⊢
    push_cast at hy ⊢
    linarith [norm_nonneg y]
  rw [← sum_subset (subset_univ (supportBox N T)) ho]
  have hh := sq_sum_le_card_mul_sum_sq (s:=supportBox N T) (f:=fun x => ‖F x‖^2)
  simp only [← pow_mul,show 2*2=4 by rfl] at hh
  exact hh.trans (mul_le_mul (support_card _ _)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
    (by positivity) (volume_pos _).le)

lemma low_slice (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a) (hb : Lift T B b)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, period q ≤ D) (hc : ∀ q ∈ S, ‖c q‖ ≤ rate E D)
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) (hf : InBox T F) (hg : InBox T G)
    (hE : Slack E) (h : Room E A.card B.card D) (hG : growth P ≤ E) (hh : DivisorCap P T E)
    (hab : (A.card:ℝ) ≤ B.card) (hx : (D:ℝ)^2 ≤ (T:ℝ)^4) :
    ‖pairing K A B β γ F G‖^4 * E^5 ≤ budget F G T := by
  have he := hE.pos
  have hw : 0 ≤ rate E D := by unfold rate; positivity
  have hb' := large_bound hT hN ha hb hK hp hs hd hw hc he.le hh hβ hγ hf hg
  refine (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ E^5)).trans ?_
  rw [mul_assoc _ _ (E^5),mul_assoc _ (volume T),← mul_assoc (volume T)]
  exact mul_le_mul_of_nonneg_left (hE.low_price hG h hab hT hx) (by positivity)

lemma high_slice (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, period q ≤ D) (hc : ∀ q ∈ S, ‖c q‖ ≤ rate E D)
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) (hf : InBox T F) (hg : InBox T G)
    (hE : Slack E) (h : Room E A.card B.card D) (hx : (T:ℝ)^4 ≤ (D:ℝ)^2) :
    ‖pairing K A B β γ F G‖^4 * E^5 ≤ budget F G T := by
  have he := hE.pos
  have hw : 0 ≤ rate E D := by unfold rate; positivity
  have hb' := large_second (B:=B) (G:=G) hT hN ha hK hp hs hd hw hc hβ hγ hf
  have hv := volume_pos T
  rw [pairing,show 4 = 2*2 by rfl,pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hb' 2)
    (by positivity : 0 ≤ E^5)).trans ?_
  simp only [mul_pow,← pow_mul,show 2*2=4 by rfl]
  calc
    _ ≤ (scalePrice T D (rate E D))^4 *
        ((1/(A.card:ℝ))^2 * (volume T * ∑ x, ‖F x‖^4)) *
        ((1/(B.card:ℝ))^2 * (volume T * ∑ x, ‖G x‖^4)) * E^5 := by
      gcongr
      · exact fourth_cs hf
      · exact fourth_cs hg
    _ = (∑ x, ‖G x‖^4) * (∑ x, ‖F x‖^4) *
        (scalePrice T D (rate E D)^4 * (1/(A.card:ℝ))^2 * (1/(B.card:ℝ))^2 *
          (volume T)^2 * E^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE.high_price h hT hx) (by positivity)

theorem slice_estimate (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a) (hb : Lift T B b)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, period q ≤ D) (hc : ∀ q ∈ S, ‖c q‖ ≤ rate E D)
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) (hf : InBox T F) (hg : InBox T G)
    (hE : Slack E) (h : Room E A.card B.card D) (hG : growth P ≤ E) (hh : DivisorCap P T E) :
    ‖pairing K A B β γ F G‖^4 * E^5 ≤ budget F G T := by
  rcases le_total ((T:ℝ)^4) ((D:ℝ)^2) with hx|hx
  · exact high_slice hT hN ha hK hp hs hd hc hβ hγ hf hg hE h hx
  rcases le_total (A.card:ℝ) (B.card:ℝ) with hab|hab
  · exact low_slice hT hN ha hb hK hp hs hd hc hβ hγ hf hg hE h hG hh hab hx
  rw [pairing_symm,budget_symm]
  exact low_slice hT hN hb ha hK hp hs hd hc hγ hβ hg hf hE h.symm hG hh hab hx

end Quartic5.Band

end
end

section

/-! Recombination of the dyadic pieces on the same grid. Only the values of
the multiplier on the physical support of the shifts need to agree. -/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge

variable {N T D : ℕ} [NeZero N] {P : Factors} {S : Finset Factors}
  {A B : Finset (Grid N)} {a b : Grid N → Quad}
  {K F G β γ : Grid N → ℂ} {c : Factors → ℂ} {E : ℝ}

def sample (N T : ℕ) (x : Grid N) : Quad :=
  if h : ∃ y ∈ box4 (5*T:ℝ), Edge.reduce N y = x then h.choose else 0

def bucket (q : Factors) : ℕ := Nat.log 2 (period q)

def cut (S : Finset Factors) (j : ℕ) := S.filter fun q => bucket q = j

def upper (j : ℕ) := (2:ℕ)^(j+1)

def fragment (N T : ℕ) (S : Finset Factors) (c : Factors → ℂ) (j : ℕ) (x : Grid N) : ℂ :=
  ∑ q ∈ cut S j, c q * ramValue q (ofQuad (sample N T x))

omit [NeZero N] in
lemma sample_at (hN : 32*T < N) {y : Quad} (hy : y ∈ box4 (5*T:ℝ)) :
    sample N T (Edge.reduce N y) = y := by
  have h : ∃ z ∈ box4 (5*T:ℝ), Edge.reduce N z = Edge.reduce N y := ⟨y,hy,rfl⟩
  rw [sample,dite_eq_left h]
  have ht := Nat.cast_nonneg (α:=ℝ) T
  exact (lift_unique hN (x:=h.choose) (y:=y)
    (by linarith [box_mem.mp h.choose_spec.1]) (by linarith [box_mem.mp hy])).mp h.choose_spec.2

omit [NeZero N] in
lemma fragment_matches (hN : 32*T < N) (S : Finset Factors) (c : Factors → ℂ) (j : ℕ) :
    Matches T (fragment N T S c j) (cut S j) c := by
  intro y hy
  rw [fragment,sample_at hN hy]

lemma fragments_sum (hN : 32*T < N) (ha : Lift T A a)
    (hK : Matches T K S c) (hf : InBox T F) :
    pairing K A B β γ F G =
      ∑ j ∈ S.image bucket, pairing (fragment N T S c j) A B β γ F G := by
  let J (x : Grid N) := ∑ j ∈ S.image bucket, fragment N T S c j x
  have he (z : Grid N) (hz : z ∈ supportBox N T) : K z = J z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [box_mem] at hy
    push_cast at hy
    have h : y ∈ box4 (5*T:ℝ) := box_mem.mpr (by linarith [norm_nonneg y])
    rw [hK _ h]
    unfold J
    simp only [fragment,cut,sample_at hN h]
    exact (sum_fiberwise_of_maps_to (g:=bucket) (fun q hq => mem_image_of_mem bucket hq) _).symm
  unfold pairing
  rw [shifted_congr ha hf J he,sum_comm (s:=S.image bucket)]
  simp only [J,sum_mul]

lemma bucket_le (q : Factors) : period q ≤ upper (bucket q) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

lemma upper_bound {q : Factors} (h : 0 < period q) : upper (bucket q) ≤ 2*period q := by
  rw [upper,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')

lemma bucket_count {L : ℝ} (hl : 0 ≤ L) (hp : ∀ q ∈ S, 0 < period q)
    (hb : ∀ q ∈ S, (period q:ℝ) ≤ exp L) :
    ((S.image bucket).card:ℝ) ≤ L/log 2 + 1 := by
  have hsub : S.image bucket ⊆ range (⌊L/log 2⌋₊+1) := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    rw [mem_range,Nat.lt_succ_iff]
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [← log_pow,← exp_le_exp,exp_log (by positivity)]
    refine le_trans ?_ (hb _ hq)
    exact_mod_cast Nat.pow_log_le_self 2 (hp _ hq).ne'
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

lemma scaled_triangle {ι : Type*} {I : Finset ι} {f : ι → ℂ} {Z : ℝ}
    (hz : 0 ≤ Z) (hI : (I.card:ℝ) ≤ E) (hh : ∀ i ∈ I, ‖f i‖^4 * E^5 ≤ Z) :
    ‖∑ i ∈ I, f i‖^4 * E ≤ Z := by
  rcases I.eq_empty_or_nonempty with h|h
  · simpa [h] using hz
  obtain ⟨j,hj,hmax⟩ := exists_max_image I (fun i => ‖f i‖) h
  have he := (Nat.cast_nonneg _).trans hI
  have hb : ‖∑ i ∈ I, f i‖ ≤ E * ‖f j‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hmax).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 4) he).trans ?_
  exact le_trans (le_of_eq (by ring)) (hh j hj)

theorem dyadic_estimate (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a) (hb : Lift T B b)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hc : ∀ q ∈ S, ‖c q‖ * period q ≤ E) (hβ : ∀ i, ‖β i‖ = 1)
    (hγ : ∀ i, ‖γ i‖ = 1) (hf : InBox T F) (hg : InBox T G)
    (hE : Slack E) (hG : growth P ≤ E) (hh : DivisorCap P T E)
    (hI : ((S.image bucket).card:ℝ) ≤ E)
    (ha' : E^40 ≤ A.card) (hb' : E^40 ≤ B.card)
    (hl : ∀ q ∈ S, E^40 ≤ period q)
    (hu : ∀ q ∈ S, E^80 * (2*(period q:ℝ))^2 ≤ A.card * (B.card:ℝ)) :
    ‖pairing K A B β γ F G‖^4 * E ≤ budget F G T := by
  rw [fragments_sum hN ha hK hf]
  refine scaled_triangle (budget_nonneg _ _ _) hI fun j hj => ?_
  have hsub (q : Factors) (h : q ∈ cut S j) := hs q (mem_filter.mp h).1
  have hn (q : Factors) (h : q ∈ S) := period_pos (A:=q) fun p hq => hp _ (hs q h hq)
  have hd (q : Factors) (h : q ∈ cut S j) : period q ≤ upper j :=
    (bucket_le q).trans_eq (congrArg upper (mem_filter.mp h).2)
  have hw (q : Factors) (h : q ∈ cut S j) : ‖c q‖ ≤ rate E (upper j) := by
    obtain ⟨h',rfl⟩ := mem_filter.mp h
    rw [rate,le_div_iff₀ (by unfold upper; positivity)]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (upper_bound (hn _ h')))
      (norm_nonneg _)).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc _ h') (by positivity)
  have hr : Room E A.card B.card (upper j) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    refine ⟨ha',hb',(hl q hq).trans (Nat.cast_le.mpr (bucket_le q)),le_trans ?_ (hu q hq)⟩
    have hx : (upper (bucket q):ℝ) ≤ 2*(period q:ℝ) := by exact_mod_cast upper_bound (hn q hq)
    gcongr
  exact slice_estimate hT hN ha hb (fragment_matches hN S c j) hp hsub hd hw
    hβ hγ hf hg hE hr hG hh

end Quartic5.Band

end
end

section

/-! Passage to the actual logarithmic scales. The gain used below is
uniform for the two sieve exponents in the whole interval [u,1]. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge Fejer

def gain (u : ℝ) : ℝ := min (1/1000) u / 100

def boundary (T : ℕ) : ℝ := exp ((1/1000) * logSize T)

def powerGain (u : ℝ) (T : ℕ) := exp (gain u * logSize T)

def halfGain (u : ℝ) (T : ℕ) := exp (gain u * (logSize T)^(0.5:ℝ))

variable {u L Z : ℝ} {N T : ℕ} {P : Factors}

lemma gain_pos (hu : 0 < u) : 0 < gain u := by unfold gain; positivity

lemma gain_mul_le (u : ℝ) : 100*gain u ≤ u := by
  unfold gain
  linarith [min_le_right ((1:ℝ)/1000) u]

lemma gain_small (u : ℝ) : 100*gain u ≤ 1/1000 := by
  unfold gain
  linarith [min_le_left ((1:ℝ)/1000) u]

lemma gain_lim (hu : 0 < u) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℕ => exp (gain u * (logSize T)^a)) atTop atTop :=
  tendsto_exp_atTop.comp (((tendsto_rpow_atTop ha).comp logSize_lim).const_mul_atTop
    (gain_pos hu))

lemma powerGain_lim (hu : 0 < u) : Tendsto (powerGain u) atTop atTop :=
  tendsto_exp_atTop.comp (logSize_lim.const_mul_atTop (gain_pos hu))

lemma halfGain_lim (hu : 0 < u) : Tendsto (halfGain u) atTop atTop :=
  gain_lim hu (by norm_num : (0:ℝ) < 0.5)

lemma log_power_le_exp (hu : 0 < u) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, (logSize T)^C ≤ exp (gain u * (logSize T)^a) := by
  filter_upwards [logSize_lim.eventually (log_cost ha (gain_pos hu) C),
    logSize_lim.eventually (eventually_gt_atTop (0:ℝ))] with T h hl
  rw [rpow_def_of_pos hl,exp_le_exp,mul_comm (log (logSize T))]
  exact h

lemma prime_upper {R : Factors} (ht : 0 < T) (hh : ∀ p ∈ R, p.absNorm ≤ T^2) :
    ∀ p ∈ R, (p.absNorm:ℝ) ≤ exp (logSize T) := by
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  intro p hp
  refine (Nat.cast_le.mpr (hh p hp)).trans ?_
  rw [Nat.cast_pow,logSize_pow,exp_log (by positivity)]
  exact pow_le_pow_right₀ hT (by decide)

lemma powerGrowth (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, ∀ P : Factors, (∀ p ∈ P, Prime p) →
      (∀ p ∈ P, p.absNorm ≤ T^2) → growth P ≤ powerGain u T := by
  filter_upwards [eventually_gt_atTop 0,logSize_lim.eventually (singular_log_bound
    (show (0:ℝ) ≤ 1 by norm_num)),log_power_le_exp hu zero_lt_one (2*1)] with T ht h hc
  intro P hp hh
  rw [rpow_one] at hc
  exact (h P hp (prime_upper ht hh)).trans hc

lemma powerCap (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, ∀ P : Factors, (∀ p ∈ P, Prime p) →
      DivisorCap P T (powerGain u T) := by
  have hg := gain_pos hu
  filter_upwards [eventual_divisor_cap (show 0 < gain u*4 by positivity)] with T h
  simpa only [powerGain,logSize,mul_assoc] using h

lemma powerSlack (hu : 0 < u) : ∀ᶠ T : ℕ in atTop, Slack (powerGain u T) := by
  filter_upwards [(powerGain_lim hu).eventually (eventually_ge_atTop 2401),
    (powerGain_lim hu).eventually (eventually_ge_atTop (8*packingConstant))] with T h₁ h₂
  exact ⟨h₁,h₂⟩

lemma countPrice (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, 2*logSize T / log 2 + 1 ≤ powerGain u T := by
  filter_upwards [logSize_lim.eventually (eventually_ge_atTop (2/log 2+1)),
    log_power_le_exp hu zero_lt_one (↑(2:ℕ):ℝ)] with T ht hl
  rw [rpow_one,rpow_natCast] at hl
  refine le_trans ?_ hl
  have ha : 1 ≤ logSize T := le_trans (le_add_of_nonneg_left (by positivity)) ht
  have hb := mul_le_mul_of_nonneg_right ht (zero_le_one.trans ha)
  rw [mul_comm (2:ℝ),mul_div_assoc]
  nlinarith

lemma period_room (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, log 2 + (logSize T)^(0.99:ℝ) ≤ (u/2)*logSize T := by
  filter_upwards [logSize_lim.eventually (cost_power (show (0.99:ℝ)<1 by norm_num) (4/u)),
    (logSize_lim.const_mul_atTop hu).eventually (eventually_ge_atTop (4*log 2))] with T hh ht
  change 4*log 2 ≤ u * logSize T at ht
  rw [rpow_one,div_mul_eq_mul_div] at hh
  linarith [(div_le_iff₀ hu).mp hh]

lemma initial_room (hu : 0 < u) (hZ : 0 ≤ Z) :
    exp (gain u * Z)^40 ≤ exp (u*Z) := by
  rw [← exp_nat_mul,exp_le_exp,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith [gain_mul_le u]) hZ

lemma boundary_room (hL : 0 ≤ logSize T) (u : ℝ) :
    powerGain u T ^ 40 ≤ boundary T := by
  rw [powerGain,boundary,← exp_nat_mul,exp_le_exp,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith [gain_small u]) hL

lemma period_estimate {a b n : ℝ}
    (h : n ≤ exp ((logSize T)^(0.99:ℝ)) * ((selLevel a T:ℝ) * selLevel b T)) :
    n ≤ exp ((logSize T)^(0.99:ℝ) + (a * logSize T / 2 + b * logSize T / 2)) := by
  rw [exp_add,exp_add]
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ?_ ?_ (by positivity) (exp_pos _).le) (exp_pos _).le)
  · exact Nat.floor_le (exp_pos _).le
  · exact Nat.floor_le (exp_pos _).le

lemma period_limit (hL : 1 ≤ logSize T) {a b n : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : n ≤ exp ((logSize T)^(0.99:ℝ)) * ((selLevel a T:ℝ) * selLevel b T)) :
    n ≤ exp (2*logSize T) := by
  refine (period_estimate h).trans (exp_le_exp.mpr ?_)
  have hh := rpow_le_rpow_of_exponent_le hL (show (0.99:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at hh
  nlinarith

lemma period_product (hu : 0 < u) (hL : 1 ≤ logSize T)
    (hr : log 2 + (logSize T)^(0.99:ℝ) ≤ (u/2)*logSize T)
    {a b n : ℝ} (hn : 0 ≤ n)
    (h : n ≤ exp ((logSize T)^(0.99:ℝ)) * ((selLevel a T:ℝ) * selLevel b T)) :
    powerGain u T ^ 80 * (2*n)^2 ≤ exp ((a+u)*logSize T) * exp ((b+u)*logSize T) := by
  have hh := period_estimate h
  have hi : 2*n ≤ exp (log 2 +
      ((logSize T)^(0.99:ℝ) + (a * logSize T / 2 + b * logSize T / 2))) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
    (by positivity : 0 ≤ powerGain u T ^ 80)).trans ?_
  rw [powerGain,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  have hq : 80*gain u ≤ u := by linarith [gain_mul_le u]
  linarith [mul_le_mul_of_nonneg_right hq (zero_le_one.trans hL)]

end Quartic5.Band

end
end

section

/-! The uniform fourth moment for the whole large-conductor part.
All scales, coefficients and cutoffs here are those of the split sieve. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge Fejer

variable {u Z : ℝ} {N T : ℕ} [NeZero N] {K F G β γ : Grid N → ℂ}
  {A B : Finset (Grid N)}

omit [NeZero N] in
lemma matches_value (f : RamSum)
    (hK : ∀ y ∈ box4 (5*T:ℝ), K (Edge.reduce N y) = (f.value (ofQuad y):ℂ)) :
    Matches T K f.S (fun q => (f.c q:ℂ)) := by
  intro y hy
  rw [hK y hy,RamSum.value,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

lemma priced_pairing (hh : ‖pairing K A B β γ F G‖^4 * exp (gain u * Z) ≤ budget F G T) :
    ‖∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x‖^4 ≤
      (∑ x, ‖G x‖^4) * (∑ x, ‖F x‖^4) * ((T:ℝ)^8 * exp (-(gain u)*Z)) := by
  rw [neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr hh

theorem long_estimate (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} {M : Level} [NeZero N] {P U : Factors} {r s : ℝ}
      {A B : Finset (Grid N)} {a b : Grid N → Quad} {K β γ F G : Grid N → ℂ},
      32*T < N → Lift T A a → Lift T B b → r ∈ Set.Icc u 1 → s ∈ Set.Icc u 1 →
      SplitData T M P U (selLevel r T) (selLevel s T) (boundary T) (gain u) →
      (∀ p ∈ P ∪ U, p.absNorm ≤ T^2) →
      (∀ y ∈ box4 (5*T:ℝ), K (Edge.reduce N y) =
        ((longPart (logSize T) P U (selLevel r T) (selLevel s T) (boundary T)).value
          (ofQuad y):ℂ)) →
      (∀ i, ‖β i‖ = 1) → (∀ i, ‖γ i‖ = 1) → InBox T F → InBox T G →
      exp ((r+u)*logSize T) ≤ A.card → exp ((s+u)*logSize T) ≤ B.card →
      ‖∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x‖^4 ≤
        (∑ x, ‖G x‖^4) * (∑ x, ‖F x‖^4) * ((T:ℝ)^8 * exp (-(gain u)*logSize T)) := by
  filter_upwards [eventually_gt_atTop 0,logSize_lim.eventually (eventually_ge_atTop (1:ℝ)),
    powerGrowth hu,powerCap hu,powerSlack hu,countPrice hu,period_room hu]
    with T hT hL hgr hcap hsl hprice hrm
  intro N M _ P U r s A B a b K β γ F G hN ha hb hr hs h hh hK hβ hγ hf hg hA hB
  let f := longPart (logSize T) P U (selLevel r T) (selLevel s T) (boundary T)
  have h0 := zero_le_one.trans hL
  have hc (q : Factors) (hq : q ∈ f.S) : ‖(f.c q:ℂ)‖ * period q ≤ powerGain u T := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h.long_coeff _ hq
  have hp (q : Factors) (hq : q ∈ f.S) : 0 < period q :=
    period_pos fun p hq' => h.prime _ (h.long.sub _ hq hq')
  have hI : ((f.S.image bucket).card:ℝ) ≤ powerGain u T :=
    (bucket_count (by positivity : 0 ≤ 2*logSize T) hp
      (fun q hq => period_limit hL hr.2 hs.2 (h.long.size q hq))).trans hprice
  have hbase : powerGain u T ^ 40 ≤ exp (u*logSize T) := initial_room hu h0
  have hA' := hbase.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (hu.le.trans hr.1)) h0)).trans hA)
  have hB' := hbase.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (hu.le.trans hs.1)) h0)).trans hB)
  refine priced_pairing (dyadic_estimate hT hN ha hb (matches_value f hK)
    h.prime h.long.sub hc hβ hγ hf hg hsl (hgr _ h.prime hh)
    (hcap _ h.prime) hI hA' hB' ?_ ?_)
  · exact fun q hq => (boundary_room h0 u).trans (h.long_big _ hq).le
  intro q hq
  exact (period_product hu hL hrm (Nat.cast_nonneg _) (h.long.size _ hq)).trans
    (mul_le_mul hA hB (exp_pos _).le (Nat.cast_nonneg _))

end Quartic5.Band

end
end

section

/-! The collision terms in the short-conductor range. The same bound
holds without a nonzero-offset assumption, since the single exact hit
at each shift contributes at most the reciprocal cardinality. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators

namespace Quartic5.Band
open Quartic5.Field Sieve Supply Edge Fejer

variable {T : ℕ} {M : Level} {N D₁ D₂ : ℕ} {P U : Factors} {A : Finset (Grid N)}
  {a : Grid N → Quad} {u E : ℝ}

def allowance (E : ℝ) := 2 * (E / E^40)

lemma reciprocalSquare (hp : ∀ p ∈ U, E^40 ≤ p.absNorm) (he : 0 < E)
    (ht : harmonicPrice U ≤ E) :
    (∑ p ∈ U, 1/(p.absNorm:ℝ)^2) ≤ E / E^40 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity))
  rw [harmonicPrice,sum_div]
  refine sum_le_sum fun p h => ?_
  rw [div_div,sq]
  exact one_div_le_one_div_of_le (mul_pos ((pow_pos he 40).trans_le (hp p h))
    (pow_pos he 40)) (mul_le_mul_of_nonneg_left (hp p h) (by positivity))

lemma bounded_bias (hp : ∀ p ∈ U, Prime p) (hl : ∀ p ∈ U, E^40 ≤ p.absNorm)
    (he : 0 < E) (ht : harmonicPrice U ≤ E) (hc : E^40 ≤ A.card)
    (ha : Lift T A a) (hT : 0 < T)
    (hsize : ∀ y : Quad, y ≠ 0 → ‖y‖ ≤ 2*((2*T:ℕ):ℝ) → log (mass y) ≤ 8*log (2*T:ℕ))
    (hprice : 8*log (2*T:ℕ) / log 2 ≤ E) :
    Bias U T A a (allowance E) := by
  intro z hz
  refine (bias_large (pow_pos he 40) hp hl ha hT hsize z hz).trans ?_
  rw [allowance,two_mul (E/E^40),← div_div]
  exact add_le_add (div_le_div₀ he.le ht (pow_pos he _) hc)
    (div_le_div_of_nonneg_right hprice (pow_pos he 40).le)

lemma halfGain_power (hu : 0 < u) (n : ℕ) :
    ∀ᶠ T : ℕ in atTop, (logSize T)^n ≤ halfGain u T := by
  simpa only [rpow_natCast,halfGain] using log_power_le_exp hu
    (by norm_num : (0:ℝ)<0.5) (n:ℝ)

lemma halfProduct (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, ∀ P : Factors, (∀ p ∈ P, Prime p) →
      (∀ p ∈ P, p.absNorm ≤ T^2) → productCost P 3 ≤ halfGain u T := by
  filter_upwards [eventually_gt_atTop 0,logSize_lim.eventually
    (singular_log_bound (localCost_nonneg 3)),
    log_power_le_exp hu (by norm_num : (0:ℝ)<0.5) (2*localCost 3)] with T ht h h'
  intro P hp hh
  exact (h P hp (prime_upper ht hh)).trans h'

lemma halfHarmonic (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, ∀ U : Factors, (∀ p ∈ U, Prime p) →
      (∀ p ∈ U, p.absNorm ≤ T^2) → harmonicPrice U ≤ halfGain u T := by
  filter_upwards [eventually_gt_atTop 0,logSize_lim.eventually prime_reciprocal_le,
    logSize_lim.eventually (eventually_ge_atTop (2:ℝ)),halfGain_power hu 2] with T ht h hl h'
  intro U hp hh
  refine (h U hp (prime_upper ht hh)).trans (le_trans ?_ h')
  nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < logSize T)]

lemma halfLog (hu : 0 < u) :
    ∀ᶠ T : ℕ in atTop, 8*log (2*T:ℕ) / log 2 ≤ halfGain u T := by
  filter_upwards [eventually_ge_atTop 2,logSize_lim.eventually
    (eventually_ge_atTop (4/log 2)),halfGain_power hu 2] with T ht h h'
  have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
  have hh : log 2 ≤ log T := Real.log_le_log (by norm_num) ht'
  have hn := logSize_pos ht
  refine le_trans ?_ h'
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  calc
    _ ≤ 4*logSize T/log 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [logSize]
      linarith
    _ = 4/log 2 * logSize T := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right h hn.le

lemma halfHeight :
    ∀ᶠ T : ℕ in atTop, ∀ y : Quad, y ≠ 0 → ‖y‖ ≤ 2*((2*T:ℕ):ℝ) →
      log (mass y) ≤ 8*log (2*T:ℕ) := by
  have hh : Tendsto (fun T : ℕ => 2*T) atTop atTop :=
    tendsto_atTop_mono (fun T => show T ≤ 2*T by omega) tendsto_id
  exact hh.eventually short_height

lemma halfPrime {u : ℝ} (hL : 1 ≤ logSize T)
    (hs : SplitData T M P U D₁ D₂ (boundary T) (gain u)) :
    ∀ p ∈ U, halfGain u T ^ 40 ≤ p.absNorm := by
  intro p hp
  refine le_trans ?_ (hs.large p hp).le
  rw [halfGain,← exp_nat_mul,exp_le_exp,← mul_assoc]
  push_cast
  have hl := zero_le_one.trans hL
  exact (mul_le_of_le_one_left (by positivity) (show 40*gain u ≤ 1 by
    linarith [gain_small u])).trans
      (rpow_le_rpow_of_exponent_le hL (by norm_num))

structure ShortScale (u : ℝ) (T : ℕ) (M : Level) : Prop where
  pos : 0 < T
  log_one : 1 ≤ logSize T
  cost : localCost 3 ≤ halfGain u T
  size : 588 ≤ halfGain u T
  modulus : (idx M:ℝ) ≤ halfGain u T
  weight : (logSize T)^10 ≤ halfGain u T
  log_est : 8*log (2*T:ℕ) / log 2 ≤ halfGain u T
  height : ∀ y : Quad, y ≠ 0 → ‖y‖ ≤ 2*((2*T:ℕ):ℝ) → log (mass y) ≤ 8*log (2*T:ℕ)
  factor : ∀ Q : Factors, (∀ p ∈ Q, Prime p) →
    (∀ p ∈ Q, p.absNorm ≤ T^2) → productCost Q 3 ≤ halfGain u T
  harmonic : ∀ Q : Factors, (∀ p ∈ Q, Prime p) →
    (∀ p ∈ Q, p.absNorm ≤ T^2) → harmonicPrice Q ≤ halfGain u T
  extra : (logSize T)^(0.99:ℝ) ≤ (1/1000) * logSize T

lemma shortScale_eventually (hu : 0 < u) (M : Level) :
    ∀ᶠ T : ℕ in atTop, ShortScale u T M := by
  filter_upwards [eventually_gt_atTop 0,logSize_lim.eventually (eventually_ge_atTop (1:ℝ)),
    (halfGain_lim hu).eventually (eventually_ge_atTop (localCost 3)),
    (halfGain_lim hu).eventually (eventually_ge_atTop 588),
    (halfGain_lim hu).eventually (eventually_ge_atTop (idx M:ℝ)),halfGain_power hu 10,
    halfLog hu,halfHeight,halfProduct hu,halfHarmonic hu,
    logSize_lim.eventually (cost_power (show (0.99:ℝ) < 1 by norm_num) 1000)]
    with T ht hl hc he hm hw hlog hh hp ha hb
  rw [rpow_one] at hb
  exact ⟨ht,hl,hc,he,hm,hw,hlog,hh,hp,ha,by linarith⟩

lemma ShortScale.harmonic_bound (h : ShortScale u T M)
    (hs : SplitData T M P U D₁ D₂ (boundary T) (gain u))
    (hp : ∀ p ∈ P ∪ U, p.absNorm ≤ T^2) : harmonicPrice U ≤ halfGain u T :=
  h.harmonic U (fun p hh => hs.prime p (mem_union_right _ hh))
    (fun p hh => hp p (mem_union_right _ hh))

lemma ShortScale.bias (h : ShortScale u T M) (hu : 0 < u)
    (hs : SplitData T M P U D₁ D₂ (boundary T) (gain u))
    (hp : ∀ p ∈ P ∪ U, p.absNorm ≤ T^2) (ha : Lift T A a)
    (hc : exp (u*(logSize T)^(0.5:ℝ)) ≤ A.card) :
    Bias U T A a (allowance (halfGain u T)) := by
  have hl := zero_le_one.trans h.log_one
  exact bounded_bias (fun p hh => hs.prime p (mem_union_right _ hh))
    (halfPrime h.log_one hs) (exp_pos _) (h.harmonic_bound hs hp)
    ((initial_room hu (by positivity)).trans hc) ha h.pos h.height h.log_est

lemma ShortScale.recip (h : ShortScale u T M)
    (hs : SplitData T M P U D₁ D₂ (boundary T) (gain u))
    (hp : ∀ p ∈ P ∪ U, p.absNorm ≤ T^2) :
    (∑ p ∈ U, 1/(p.absNorm:ℝ)^2) ≤ halfGain u T / halfGain u T ^ 40 :=
  reciprocalSquare (halfPrime h.log_one hs) (exp_pos _) (h.harmonic_bound hs hp)

end Quartic5.Band

end
end
