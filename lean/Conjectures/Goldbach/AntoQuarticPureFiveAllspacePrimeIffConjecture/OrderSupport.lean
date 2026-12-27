import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitPrimes
-- SPDX-License-Identifier: Apache-2.0

/-!
# Residues of the order of index four

A fixed change to each of sixteen parity classes moves it to the class of
one, leaving the residues at all primes away from two unchanged. We use
the same translation on both ends of an edge. The second end is a unit
above two because the displacement is zero in every residual field there.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Supply
open Quartic5.Field Residue Edge Orders

variable {m : Level} {x y : Quad} {T : ℕ}

def thinBox (T : ℕ) := (primeBox T).filter InOrder

lemma thinBox_subset (T : ℕ) : thinBox T ⊆ primeBox T := filter_subset _ _
lemma thinBox_mem (h : x ∈ thinBox T) : ‖x‖ ≤ (T:ℝ) ∧ good x ∧ T^2 < nval x :=
  primeBox_mem.mp (thinBox_subset _ h)
lemma thinBox_order (h : x ∈ thinBox T) : InOrder x := (mem_filter.mp h).2
lemma thinBox_sub (T : ℕ) : thinBox T ⊆ countSet 1 0 T :=
  (thinBox_subset T).trans (primeBox_sub T)

def OrderClass {m : Level} (r : Residue.Ring m) : Prop :=
  IsUnit r ∧ ∃ p : Quad, InOrder p ∧ res m p = r

lemma thinBox_unit (hm : 0 < m) (ht : idx m ≤ T^2) (h : x ∈ thinBox T) :
    IsUnit (res m x) := primeBox_unit hm ht (thinBox_subset _ h)

lemma thinBox_class (hm : 0 < m) (ht : idx m ≤ T^2) (h : x ∈ thinBox T) :
    OrderClass (res m x) := ⟨thinBox_unit hm ht h,x,thinBox_order h,rfl⟩

lemma order_of_mod (he : res (level 2) x = res (level 2) y) (hy : InOrder y) : InOrder x := by
  rw [res_eq,congruent_level] at he
  simp only [InOrder,even_iff_two_dvd] at hy ⊢
  have hd := he.2.2
  norm_num at hd
  omega

lemma order_of_one (he : res (level 2) x = 1) : InOrder x :=
  order_of_mod (he.trans (res_one _).symm) (y:=one) ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩

lemma OrderClass.order {r : Residue.Ring m} (hr : OrderClass r)
    (h₂ : m ≤ level 2) (he : res m x = r) : InOrder x := by
  obtain ⟨_,y,hy,rfl⟩ := hr
  apply order_of_mod _ hy
  rw [res_eq] at he ⊢
  exact h₂ he

lemma thin_part (h₂ : m ≤ level 2) [DecidableEq (Residue.Ring m)]
    {r : Residue.Ring m} (hr : OrderClass r) (T : ℕ) :
    Cell.part (res m) (thinBox T) r = Cell.part (res m) (primeBox T) r := by
  ext x
  simp only [Cell.part,thinBox,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hr.order h₂ h.2⟩,h.2⟩⟩

def supportSet (m : Level) [Fintype (Residue.Ring m)] :=
  univ.filter (OrderClass (m:=m))

lemma in_support [Fintype (Residue.Ring m)] {x : Residue.Ring m} :
    x ∈ supportSet m ↔ OrderClass x := by simp [supportSet]

lemma OrderClass.shift {r : Residue.Ring m} (hr : OrderClass r) (g : Fejer.Expo) :
    OrderClass (r * (residueUnit m g : Residue.Ring m)) := by
  obtain ⟨h,p,hp,rfl⟩ := hr
  refine ⟨h.mul (residueUnit m g).isUnit,prod p (Fejer.unitVec g),hp.mul
    (Fejer.unitVec_order g),?_⟩
  rw [res_mul,residueUnit_val,← Fejer.unitVec_eval]
  rfl

private lemma two_solution {R : Type*} [CommRing R] [IsDomain R] [Finite R] :
    ∃ b : R, (2:R) ≠ 0 → 1-2*b = 0 := by
  by_cases h : (2:R) = 0
  · exact ⟨0,fun hn => (hn h).elim⟩
  have hi : Function.Injective (fun x : R => 2*x) := fun _ _ => mul_left_cancel₀ h
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi 1
  exact ⟨b,fun _ => sub_eq_zero.mpr hb.symm⟩

private lemma odd_congruences (hm : 0 < m) :
    ∃ q : O, ∀ I ∈ primesAbove m, (2:O ⧸ I) ≠ 0 →
      1-2*Ideal.Quotient.mk I q = 0 := by
  have hp (I) (hI : I ∈ primesAbove m) : I.IsPrime ∧ I ≠ ⊥ :=
    ⟨Ideal.isPrime_of_prime (Covers.above_prime hm hI),(Covers.above_prime hm hI).ne_zero⟩
  have hc (I : ↥(primesAbove m)) :
      ∃ b : O ⧸ I.1, (2 : O ⧸ I.1) ≠ 0 → 1-2*b = 0 := by
    have : I.val.IsPrime := (hp _ I.property).1
    have : Finite (O ⧸ I.val) := quot_finite (bot_lt_iff_ne_bot.mpr (hp _ I.property).2)
    exact two_solution
  choose b hb using hc
  obtain ⟨q,hq⟩ := prime_ideals_crt _ hp b
  refine ⟨q,fun I hI ht => ?_⟩
  have he : Ideal.Quotient.mk I q = b ⟨I,hI⟩ := congrFun hq ⟨I,hI⟩
  rw [he]
  exact hb ⟨I,hI⟩ ht

/-- A multiplier congruent to one modulo two, vanishing in all odd
residue fields attached to the current modulus. -/
lemma parity_multiplier (hm : 0 < m) :
    ∃ k : Quad, res (level 2) k = 1 ∧
    ∀ I ∈ primesAbove m, (2 : O ⧸ I) ≠ 0 → res I k = 0 := by
  obtain ⟨q,hq⟩ := odd_congruences hm
  obtain ⟨k,hk⟩ := ofQuad_onto (1-2*q)
  refine ⟨k,?_,?_⟩
  · change Ideal.Quotient.mk (level 2) (ofQuad k) = 1
    have h : Ideal.Quotient.mk (level 2) (2:O) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem,level,Nat.cast_ofNat]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hk,map_sub,map_one,map_mul,h,zero_mul,sub_zero]
  intro I hI ht
  change Ideal.Quotient.mk I (ofQuad k) = 0
  rw [hk,map_sub,map_one,map_mul,map_ofNat]
  exact hq I hI ht

lemma res_zero_of_parity {I : Ideal O} (hp : I.IsPrime)
    (ht : (2:O ⧸ I) = 0) {z : Quad} (hz : Parity z) : res I z = 0 := by
  have hr : Ideal.Quotient.mk I root = 1 := by
    have he := congrArg (Ideal.Quotient.mk I) root_sq
    rw [map_pow,map_sub,map_one,map_mul,map_ofNat,ht,zero_mul] at he
    have hs : (Ideal.Quotient.mk I root - 1)^2 = 0 := by
      linear_combination he - (Ideal.Quotient.mk I root)*ht
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs)
  rcases z with ⟨a,b,c,d⟩
  obtain ⟨⟨hc,hd⟩,he⟩ := hz
  have vanish (x : ℤ) (hx : Even x) : (x : O ⧸ I) = 0 := by
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp hx
    rw [hv,Int.cast_mul,Int.cast_ofNat,ht,zero_mul]
  change Ideal.Quotient.mk I (ofQuad (a,b,c,d)) = 0
  rw [ofQuad_def,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    map_intCast,map_intCast,map_intCast,map_intCast,hr,mul_one,mul_one,
    vanish c hc,vanish d hd,zero_mul,add_zero,add_zero,← Int.cast_add,vanish _ he]

def adjust (k : Quad) (i : Grid 2) : Quad := prod k (one - Residue.lift i)

lemma corrected (k : Quad) (hk : res (level 2) k = 1) (v : Quad) :
    res (level 2) (v + adjust k (reduce 2 v)) = 1 := by
  have h : res (level 2) (Residue.lift (reduce 2 v)) = res (level 2) v :=
    (res_eq ..).mpr ((reduce_eq ..).mp (lift_eq _))
  rw [adjust,map_add,res_mul,hk,one_mul,map_sub,h,res_one,add_sub_cancel]

lemma corrected_unit (hm : 0 < m) {k : Quad}
    (hk : ∀ I ∈ primesAbove m, (2 : O ⧸ I) ≠ 0 → res I k = 0)
    (v : Quad) (i : Grid 2) (hv : IsUnit (res m v))
    (ht : ∀ I ∈ primesAbove m, (2 : O ⧸ I) = 0 → res I (v + adjust k i) = 1) :
    IsUnit (res m (v + adjust k i)) := by
  rw [Covers.unit_iff hm] at hv ⊢
  intro I hi
  have : I.IsPrime := Ideal.isPrime_of_prime (Covers.above_prime hm hi)
  have hs (w : Quad) : Covers.project m I (res m w) = res I w :=
    Covers.project_mk hm hi _
  rw [hs]
  by_cases h : (2:O ⧸ I) = 0
  · rw [ht I hi h]
    exact one_ne_zero
  have hh := hv I hi
  rw [hs] at hh
  rwa [map_add,adjust,res_mul,hk I hi h,zero_mul,add_zero]

lemma correction (hm : 0 < m) {z : Quad} (hz : Parity z) :
    ∃ k : Quad, ∀ v : Quad, IsUnit (res m v) → IsUnit (res m v + res m z) →
      OrderClass (res m v + res m (adjust k (reduce 2 v))) ∧
      OrderClass (res m v + res m (adjust k (reduce 2 v)) + res m z) := by
  obtain ⟨k,hk,hk'⟩ := parity_multiplier hm
  refine ⟨k,fun v hv hw => ?_⟩
  have h := corrected k hk v
  have h' := order_of_one h
  have hc (I : Ideal O) (ht : (2:O ⧸ I) = 0) : res I (v + adjust k (reduce 2 v)) = 1 := by
    have hs : level 2 ≤ I := by
      rw [level,Ideal.span_singleton_le_iff_mem,Nat.cast_ofNat,← Ideal.Quotient.eq_zero_iff_mem,
        map_ofNat,ht]
    rw [← res_one I,res_eq]
    rw [← res_one (level 2),res_eq] at h
    exact hs h
  rw [← map_add,← map_add]
  constructor
  · exact ⟨corrected_unit hm hk' v _ hv (fun _ _ => hc _),_,h',rfl⟩
  have ho : InOrder (v + adjust k (reduce 2 v) + z) := by
    rw [← sub_neg_eq_add]
    exact h'.sub hz.1.neg
  refine ⟨?_,_,ho,rfl⟩
  rw [add_right_comm]
  apply corrected_unit hm hk'
  · rwa [map_add]
  intro I hI ht
  rw [add_right_comm,map_add,hc I ht,res_zero_of_parity
    (Ideal.isPrime_of_prime (Covers.above_prime hm hI)) ht hz,add_zero]

end Quartic5.Supply
end
