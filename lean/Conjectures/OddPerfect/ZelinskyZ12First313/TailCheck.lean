import Conjectures.OddPerfect.ZelinskyZ12First313.Middle

namespace Conjectures.OddPerfect.ZelinskyZ12First313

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

end Z12Pair

end Conjectures.OddPerfect.ZelinskyZ12First313
