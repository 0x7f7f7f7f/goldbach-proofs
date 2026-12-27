import Mathlib

namespace G355M

def stride (w : Nat) := w + 6 * 397

-- Each copy is displaced by at most p-1 columns. Five doubling steps
-- and the final shift therefore fit in the guard columns of every row.
def block (w p e raw : Nat) : Nat → Nat
  | 0 =>
    let n := stride w / p + 1
    ((raw % 2 ^ p) * ((2 ^ (p * n) - 1) / (2 ^ p - 1))) % 2 ^ stride w
  | k+1 =>
    let b := block w p e raw k
    b ||| ((b >>> ((e * 2 ^ k) % p)) <<< (2 ^ k * stride w))

private def tile (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2 ^ p * tile p n

private theorem geom (p n : Nat) :
    2 ^ (p * n) - 1 = (2 ^ p - 1) * tile p n := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (p * n)), tile, Nat.mul_add,
      Nat.mul_one, Nat.mul_left_comm (2 ^ p - 1), ← ih, Nat.mul_sub, Nat.mul_one]
    have h : 2 ^ p ≤ 2 ^ p * 2 ^ (p * n) := by
      simpa using Nat.mul_le_mul_left (2 ^ p) (Nat.one_le_two_pow (n := p * n))
    have h' := Nat.two_pow_pos p
    omega

private theorem tile_bit {p v : Nat} (hv : v < 2 ^ p)
    (n i : Nat) (hi : i < p * n) :
    (v * tile p n).testBit i = v.testBit (i % p) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [Nat.mul_succ] at hi
    rw [tile, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm v]
    by_cases h : i < p
    · rw [Nat.mod_eq_of_lt h]
      have ht := Nat.testBit_mod_two_pow (v + 2 ^ p * (v * tile p n)) p i
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, decide_eq_true h, Bool.true_and] at ht
      exact ht.symm
    · have h' : i ≥ p := Nat.le_of_not_lt h
      rw [Nat.mod_eq_sub_mod h']
      calc
        _ = (v + 2 ^ p * (v * tile p n)).testBit (i - p + p) := by rw [Nat.sub_add_cancel h']
        _ = _ := by
          rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p),
            Nat.div_eq_of_lt hv, Nat.zero_add]
          exact ih _ (by omega)

private theorem base_bit {w p e raw x : Nat} (hp : 0 < p) (hx : x < stride w) :
    (block w p e raw 0).testBit x = raw.testBit (x % p) := by
  have hm := Nat.mod_lt (stride w) hp
  have hd := Nat.mod_add_div (stride w) p
  have hx' : x < p * (stride w / p + 1) := by rw [Nat.mul_succ]; omega
  have hpow : 1 < 2 ^ p := Nat.one_lt_pow (by omega) (by decide)
  simp only [block, Nat.testBit_mod_two_pow, decide_eq_true hx, Bool.true_and]
  rw [Nat.div_eq_of_eq_mul_right (by omega : 0 < 2 ^ p - 1) (geom p _),
    tile_bit (Nat.mod_lt raw (Nat.two_pow_pos p)) _ _ hx', Nat.testBit_mod_two_pow,
    decide_eq_true (Nat.mod_lt x hp), Bool.true_and]

private theorem block_bit {w p e raw k y x : Nat} (hp : 0 < p) (hp' : p ≤ 397)
    (hx : x + k * 397 < stride w) (hy : y < 2 ^ k)
    (hit : raw.testBit ((x + e * y) % p) = true) :
    (block w p e raw k).testBit (y * stride w + x) = true := by
  induction k generalizing y x with
  | zero =>
    have hz : y = 0 := by simp at hy; exact hy
    subst y
    simpa only [Nat.zero_mul, Nat.zero_add, base_bit hp (by simpa using hx : x < stride w),
      Nat.mul_zero, Nat.add_zero] using hit
  | succ k ih =>
    rw [Nat.pow_succ] at hy
    rw [block, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : y < 2 ^ k
    · rw [Nat.succ_mul, ← Nat.add_assoc] at hx
      exact Or.inl (ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hx) h hit)
    right
    let z := y - 2 ^ k
    let s := (e * 2 ^ k) % p
    have hz : y = z + 2 ^ k := (Nat.sub_add_cancel (by omega : 2 ^ k ≤ y)).symm
    have hs : s < p := Nat.mod_lt _ hp
    have hi : y * stride w + x = 2 ^ k * stride w + (z * stride w + x) := by
      rw [hz, Nat.add_mul, Nat.add_comm (z * stride w), Nat.add_assoc]
    have he : (x + s + e * z) % p = (x + e * y) % p := by
      rw [hz, Nat.mul_add, Nat.add_right_comm x s, ← Nat.add_assoc x (e * z) (e * 2 ^ k), Nat.add_mod_mod]
    rw [hi, Nat.testBit_shiftLeft, decide_eq_true (by omega : 2 ^ k * stride w +
      (z * stride w + x) ≥ 2 ^ k * stride w), Bool.true_and, Nat.add_sub_cancel_left,
      Nat.testBit_shiftRight, show s + (z * stride w + x) = z * stride w + (x + s) by omega]
    apply ih (x := x + s) (y := z) (by omega) (by omega)
    rwa [he]

theorem block_read {w p e raw k y x t : Nat} (hp : 0 < p) (hp' : p ≤ 397)
    (hk : k ≤ 5) (hx : x < w) (hy : y < 2 ^ k) (ht : t < p)
    (hit : raw.testBit ((x + e * y + t) % p) = true) :
    (block w p e raw k >>> t).testBit (y * stride w + x) = true := by
  rw [Nat.testBit_shiftRight, show t + (y * stride w + x) = y * stride w + (x + t) by omega]
  apply block_bit hp hp' (by unfold stride; omega) hy
  rwa [Nat.add_right_comm x t]

end G355M
