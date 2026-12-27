import Conjectures.GaussianBeal.CubeLargePair.GBLineCore
import Mathlib.RingTheory.Coprime.Lemmas

namespace Dual
open GaussianBealOdd
open Zsqrtd

variable {a b c : G} {m n : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem normConj (z : G) : N (star z) = N z := by
  apply Int.ofNat_inj.mp
  rw [N_cast, N_cast, re_star, im_star, neg_sq]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem conjugatePair (s : Solution a b c 3 m n) :
    Solution (star a) (star b) (star c) 3 m n := by
  refine ⟨by rw [normConj]; exact s.ha, by rw [normConj]; exact s.hb,
    by rw [normConj]; exact s.hc, s.hx, s.hy, s.hz,
    s.ab.map (starRingEnd G), s.ac.map (starRingEnd G), s.bc.map (starRingEnd G), ?_⟩
  rw [← star_pow, ← star_pow, ← star_pow, ← star_add, s.eqn]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rotatePair (om : Odd m) (s : Solution a b c 3 m n) (u : G) (hu : N u = 1) (four : u^4=1) :
    Solution ((u^n)^3*a) ((u^n)^m*b) (u*c) 3 m n := by
  have unit : IsUnit u := norm_eq_one_iff.mp hu
  have v : (u^n)^4 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, four, one_pow]
  have x : ((u^n)^3)^3 = u^n := by
    calc
      _ = (u^n)^4*(u^n)^4*(u^n) := by ring
      _ = _ := by rw [v, one_mul, one_mul]
  have y : ((u^n)^m)^m = u^n := by
    obtain ⟨j,rfl⟩ := om
    rw [← pow_mul, show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring, pow_add, pow_mul, v, one_pow, one_mul, pow_one]
  refine ⟨by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.ha,
    by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.hb,
    by simpa only [N_mul,hu,one_mul] using s.hc, s.hx, s.hy, s.hz,
    (isCoprime_mul_units_left ((unit.pow n).pow 3) ((unit.pow n).pow m) _ _).mpr s.ab,
    (isCoprime_mul_units_left ((unit.pow n).pow 3) unit _ _).mpr s.ac,
    (isCoprime_mul_units_left ((unit.pow n).pow m) unit _ _).mpr s.bc, ?_⟩
  rw [mul_pow, mul_pow ((u^n)^m) b, mul_pow u c, x, y, ← mul_add, s.eqn]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem swapPair (s : Solution a b c 3 m n) : Solution (-a) c b 3 n m := by
  refine ⟨by simpa using s.ha,s.hc,s.hb,s.hx,s.hz,s.hy,s.ac.neg_left,s.ab.neg_left,s.bc.symm,?_⟩
  rw [← s.eqn]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sectorPair (om : Odd m) (s : Solution a b c 3 m n) (le : N c ^ n ≤ N b ^ m) :
    ∃ a' b' c' : G, Solution a' b' c' 3 m n ∧ N c' ^ n ≤ N b' ^ m ∧ 0 ≤ c'.im ∧ c'.im ≤ c'.re := by
  rcases c with ⟨x,y⟩
  have q : (0 ≤ y ∧ y ≤ x) ∨
      (0 ≤ -y ∧ -y ≤ x) ∨ (0 ≤ -y ∧ -y ≤ -x) ∨
      (0 ≤ y ∧ y ≤ -x) ∨ (0 ≤ -x ∧ -x ≤ y) ∨
      (0 ≤ -x ∧ -x ≤ -y) ∨ (0 ≤ x ∧ x ≤ -y) ∨
      (0 ≤ x ∧ x ≤ y) := by omega
  rcases q with h|h|h|h|h|h|h|h
  · exact ⟨_,_,_,s,le,h⟩
  · exact ⟨_,_,_,conjugatePair s,by simpa only [normConj] using le,h⟩
  · refine ⟨_,_,_,rotatePair om s (-1) (by decide) (by decide), ?_, ?_⟩
    · simpa only [normConj,N_mul,N_pow,N_neg,one_pow,one_mul,show N (⟨0,-1⟩:G)=1 by decide,show N (⟨0,1⟩:G)=1 by decide,show N (1:G)=1 by decide] using le
    simpa using h
  · refine ⟨_,_,_,rotatePair om (conjugatePair s) (-1) (by decide) (by decide), ?_, ?_⟩
    · simpa only [normConj,N_mul,N_pow,N_neg,one_pow,one_mul,show N (⟨0,-1⟩:G)=1 by decide,show N (⟨0,1⟩:G)=1 by decide,show N (1:G)=1 by decide] using le
    simpa using h
  · refine ⟨_,_,_,rotatePair om s ⟨0,-1⟩ (by decide) (by decide), ?_, ?_⟩
    · simpa only [normConj,N_mul,N_pow,N_neg,one_pow,one_mul,show N (⟨0,-1⟩:G)=1 by decide,show N (⟨0,1⟩:G)=1 by decide,show N (1:G)=1 by decide] using le
    simpa using h
  · refine ⟨_,_,_,rotatePair om (conjugatePair s) ⟨0,-1⟩ (by decide) (by decide), ?_, ?_⟩
    · simpa only [normConj,N_mul,N_pow,N_neg,one_pow,one_mul,show N (⟨0,-1⟩:G)=1 by decide,show N (⟨0,1⟩:G)=1 by decide,show N (1:G)=1 by decide] using le
    simpa using h
  · refine ⟨_,_,_,rotatePair om s ⟨0,1⟩ (by decide) (by decide), ?_, ?_⟩
    · simpa only [normConj,N_mul,N_pow,N_neg,one_pow,one_mul,show N (⟨0,-1⟩:G)=1 by decide,show N (⟨0,1⟩:G)=1 by decide,show N (1:G)=1 by decide] using le
    simpa using h
  · refine ⟨_,_,_,rotatePair om (conjugatePair s) ⟨0,1⟩ (by decide) (by decide), ?_, ?_⟩
    · simpa only [normConj,N_mul,N_pow,N_neg,one_pow,one_mul,show N (⟨0,-1⟩:G)=1 by decide,show N (⟨0,1⟩:G)=1 by decide,show N (1:G)=1 by decide] using le
    simpa using h

end Dual
