import Conjectures.GaussianBeal.QuinticSevenGap.FinishDefs

namespace QSG

def tailGates : List (Nat × Nat) :=
  [(229,107),(229,122),(241,64),(241,177),(277,60),(277,217),
   (313,25),(313,288),(337,148),(337,189),(349,136),(349,213)]

def reject (x y i j p e : Nat) : Bool :=
  let t := ((x + e*y) % p) ^ 7 % p
  let u := ((i + e*j + G33.shiftBy p e) % p) ^ 5 % p
  !(G33.cubeList p p).testBit ((t + p - u) % p)

def checkPoint (x y a b q : Nat) : Bool :=
  let i := a + 117 * (q % 420)
  let j := b + 117 * (q / 420)
  tailGates.any (fun g => reject x y i j g.1 g.2) || blocked x y i j

theorem checkPoint_sound {x y a b i j : Nat} (hi : i < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j))
    (ok : checkPoint x y a b (420*j+i) = true) :
    blocked x y (a + 117*i) (b + 117*j) = true := by
  have hm : (420*j+i) % 420 = i := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have hd : (420*j+i) / 420 = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 420),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  simp only [checkPoint,hm,hd,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with ⟨g,hg,h⟩ | h
  · have good : ∀ g ∈ tailGates, 0 < g.1 ∧ (g.2*g.2+1) % g.1 = 0 := by decide +kernel
    obtain ⟨hp,he⟩ := good g hg
    obtain ⟨z,hz,hz'⟩ := surv g.1 g.2 hp he
    simp only [reject, G33.res_sub hp hz', G33.cubeBit hz,Bool.not_true] at h
    cases h
  · exact h

def sparse (x y a b : Nat) : Nat → Nat → Nat → Bool
  | 0, q, v => v == 0 || checkPoint x y a b q
  | n+1, q, v =>
    v == 0 ||
      (sparse x y a b n q (v % (2 ^ (2 ^ n))) &&
       sparse x y a b n (q + 2 ^ n) (v >>> (2 ^ n)))

theorem sparse_sound {x y a b n q v i : Nat} (hi : i < 2 ^ n)
    (hit : v.testBit i = true) (ok : sparse x y a b n q v = true) :
    checkPoint x y a b (q+i) = true := by
  induction n generalizing i q v with
  | zero =>
    have : i = 0 := by simpa using hi
    rw [sparse, Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with h|h
    · simp [h] at hit
    · rwa [this, Nat.add_zero]
  | succ n ih =>
    rw [sparse, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
    rcases ok with h | ⟨lo,high⟩
    · simp [h] at hit
    rw [Nat.pow_succ] at hi
    by_cases h : i < 2 ^ n
    · exact ih h (by rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,hit]) lo
    · have h' := Nat.add_sub_of_le (by omega : 2 ^ n ≤ i)
      rw [show q + i = q + 2 ^ n + (i - 2 ^ n) by omega]
      exact ih (by omega) (by rw [Nat.testBit_shiftRight, h',hit]) high

end QSG
