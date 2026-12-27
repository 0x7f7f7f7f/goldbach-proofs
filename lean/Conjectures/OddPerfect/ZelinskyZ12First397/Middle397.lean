import Conjectures.OddPerfect.ZelinskyZ12First397.Middle

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! Closing a larger portion of the 17,397 branch. -/
namespace Z12Pair
open Zed08

def cutPoint (D T L U M : ℕ) : ℕ :=
  let R := if 268435456 ≤ M then 16384 else
    if 67108864 ≤ M then 8192 else
    if 16777216 ≤ M then 4096 else
    if 4194304 ≤ M then 2048 else
    if 1048576 ≤ M then 1024 else
    if 262144 ≤ M then 512 else
    if 65536 ≤ M then 256 else
    if 16384 ≤ M then 128 else
    if 4096 ≤ M then 64 else
    if 1024 ≤ M then 32 else
    if 256 ≤ M then 16 else
    if 64 ≤ M then 8 else
    if 16 ≤ M then 4 else
    if 4 ≤ M then 2 else 1
  min (U+1) (max L (T/D+max 1 (T/(D*R))))

def stronger (P T m : ℕ) : Bool :=
  clears P T m ||
  let D := T-P
  let L := max (m+2) (T/D+1)
  let U := (2*T-1)/D
  U < L ||
  let g := Nat.gcd D (2*T)
  let M := D/g
  let c := cutPoint D T L U M
  let r := (T+3)/g * hint D 64 D (2*T % D) 0 1 + M - (sumFloor D T c U % M)
  intervalCheck P T L U c r

theorem stronger_sound {P T m u v : ℕ} (hc : stronger P T m = true)
    (hpt : P < T) (hu : 1 < u) (huo : Odd u) (hvo : Odd v)
    (huv : u < v) (hm : m+2 ≤ u) (hT : T < (T-P)*u) (hU : (T-P)*u < 2*T)
    (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  have hLo := max_le hm (show T/(T-P)+1 ≤ u from Nat.div_lt_of_lt_mul hT)
  have hHi : u ≤ (2*T-1)/(T-P) := by
    rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpt),mul_comm u]
    omega
  simp only [stronger,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with h|h|h
  · exact clears_sound h hpt hu huo hvo huv hm hT he
  · omega
  exact intervalCheck_sound h hpt hu huo hvo huv hT hLo hHi he

def middleBand (P T m : ℕ) : Bool :=
  stepCheck P T m 4 fun x =>
    stepCheck (P*x) (T*(x-1)) x 3 fun y =>
      stronger (P*x*y) (T*(x-1)*(y-1)) y

theorem middleBand_sound {P T m : ℕ} {l : List ℕ} (hc : middleBand P T m = true)
    (hp : Odd P) (ht : Even T) (hpt : P < T) (hT : 2 ≤ T)
    (hm : 256 ≤ m) (hs : Tail P T m 4 l) : False := by
  obtain ⟨x,y,u,v,rfl⟩ : ∃ x y u v, l = [x,y,u,v] := by
    match l with
    | [x,y,u,v] => exact ⟨x,y,u,v,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [Tail] at hs
  obtain ⟨hc₁,hp₁,ht₁,hpt₁,hT₁,hm₁,hs₁⟩ :=
    stepCheck_sound (n:=2) hc hp ht hpt hT hm hs
  obtain ⟨hc₂,hp₂,ht₂,hpt₂,hT₂,hm₂,hs₂⟩ :=
    stepCheck_sound (n:=1) hc₁ hp₁ ht₁ hpt₁ hT₁ hm₁ hs₁
  obtain ⟨hlo,hhi,_,_,_⟩ := step_bounds (n:=0) hp₂ ht₂ hpt₂ hT₂ hm₂ hs₂
  obtain ⟨hu,huo,hyu⟩ := hs₂.2.1 u List.mem_cons_self
  obtain ⟨_,hvo,_⟩ := hs₂.2.1 v (by simp)
  have huv := (List.pairwise_cons.mp hs₂.1).1 v List.mem_cons_self
  have hyo := (hs₁.2.1 y List.mem_cons_self).2.1
  have he := hs₂.2.2.2
  simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
  rw [← mul_assoc,← mul_assoc] at he
  apply stronger_sound hc₂ hpt₂ hu.one_lt huo hvo huv _ hlo hhi he
  rw [Nat.odd_iff] at hyo huo
  omega

set_option maxHeartbeats 8000000 in
theorem checked_middle397 : middleBand 101235 101376 1399 = true := by decide +kernel

theorem fifth_le_397 {x y u v : ℕ}
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*397*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(397-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) :
    x ≤ 1399 := by
  by_contra! hx
  apply middleBand_sound (l:=[x,y,u,v]) checked_middle397
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro p h
    have hpr := hp p h
    have hm' : 1399 < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),hm'⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl,
      ← mul_assoc]
    exact he

end Z12Pair

end Conjectures.OddPerfect.ZelinskyZ12First397
