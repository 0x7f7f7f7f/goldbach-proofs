import Conjectures.GaussianBeal.ResidualNineteen.Base

namespace QSG

-- Tile the p-bit mask without a carry at the junction of two copies.
def comb (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ p * comb p k + 1

private theorem append_bound {v a j n : Nat} (hv : v < 2 ^ j) (ha : a < 2 ^ n) :
    2 ^ j * a + v < 2 ^ (j+n) := by
  have h := Nat.add_lt_add_left hv (2 ^ j * a)
  have hi := Nat.mul_le_mul_left (2 ^ j) (show a + 1 ≤ 2 ^ n from ha)
  rw [Nat.mul_succ] at hi
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le h hi

theorem comb_spec {p u : Nat} (hu : u < 2 ^ p) (n : Nat) :
    comb p n * u < 2 ^ (p*n) ∧
    ∀ i, i < p*n → (comb p n * u).testBit i = u.testBit (i % p) := by
  induction n with
  | zero => simp [comb]
  | succ n ih =>
    rw [comb, Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.mul_succ]
    constructor
    · rw [Nat.add_comm (p * n)]
      exact append_bound hu ih.1
    intro i hi
    rw [Nat.testBit_two_pow_mul_add _ hu]
    by_cases h : i < p
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    rw [if_neg h, ih.2 _ (by omega), Nat.mod_eq_sub_mod (by omega : p ≤ i)]

-- Split the 228 rows into three sets of 76 rows. In each set the starts
-- are 1260 bits apart before the phase correction.
def entry (p e d j : Nat) : Nat :=
  1260 * j + 420 * d + (193 - (e * (3 * j + d)) % p)

def rod (p e d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2 ^ entry p e d j + rod p e d j

set_option maxRecDepth 8000 in
private theorem rod_spec {p e d u : Nat} (hu : u < 2 ^ 900) (n : Nat) :
    rod p e d n * u < 2 ^ (1260*n + 420*d) ∧
    ∀ j, j < n → ∀ i, i < 900 →
      (rod p e d n * u).testBit (entry p e d j + i) = u.testBit i := by
  induction n with
  | zero =>
    rw [rod, Nat.zero_mul]
    exact ⟨Nat.two_pow_pos _, fun j hj => False.elim (by omega)⟩
  | succ n ih =>
    rw [rod, Nat.add_mul]
    have hlo : 1260*n + 420*d ≤ entry p e d n := Nat.le_add_right _ _
    have hupp : entry p e d n + 900 ≤ 1260*n.succ + 420*d := by
      unfold entry
      rw [Nat.mul_succ]
      omega
    have hprev := Nat.lt_of_lt_of_le ih.1 (Nat.pow_le_pow_right (by decide : 0 < 2) hlo)
    constructor
    · exact Nat.lt_of_lt_of_le (append_bound hprev hu)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hupp)
    intro j hj i hi
    rw [Nat.testBit_two_pow_mul_add _ hprev]
    by_cases h : j < n
    · have hmul := Nat.mul_le_mul_left 1260 (show j+1 ≤ n from h)
      rw [Nat.mul_succ] at hmul
      have h' : entry p e d j + i < entry p e d n := by unfold entry; omega
      rw [if_pos h', ih.2 j h _ hi]
    · have : j = n := by omega
      subst j
      rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

def unitGrid (p e t d : Nat) : Nat := rod p e d 76 * comb p t

def chooseRows (d : Nat) : Nat := G33.tile (2 ^ 420 - 1) 1260 7 <<< (420*d + 193)

def partialGrid (base d u : Nat) : Nat := (base * u) &&& chooseRows d

set_option maxRecDepth 8000 in
theorem partial_bit {p e t u q j d : Nat} (hp : 0 < p) (hp' : p ≤ 193)
    (ht : 613 ≤ p * t) (ht' : p * t ≤ 900) (hu : u < 2 ^ p)
    (hq : q < 420) (hj : j < 76) :
    (partialGrid (unitGrid p e t d) d u).testBit (193 + (420 * (3*j+d) + q)) =
      u.testBit ((q + e * (3*j+d)) % p) := by
  have h := comb_spec hu t
  have hv := Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide : 0 < 2) ht')
  have hm := Nat.mod_lt (e * (3*j+d)) hp
  have hi : q + e * (3*j+d) % p < p*t := by omega
  have he : 193 + (420 * (3*j+d) + q) =
      entry p e d j + (q + e * (3*j+d) % p) := by unfold entry; omega
  have hs : (chooseRows d).testBit (193 + (420 * (3*j+d) + q)) = true := by
    rw [chooseRows,Nat.testBit_shiftLeft,Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega), ?_⟩
    rw [show 193 + (420 * (3*j+d) + q) - (420*d + 193) = 1260 * j + q by omega]
    apply G33.readTile
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : q < 1260), Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hq
    · omega
  rw [partialGrid,Nat.testBit_and,hs,Bool.and_true,unitGrid,Nat.mul_assoc,he,
    (rod_spec hv 76).2 j hj _ (by omega), h.2 _ hi,Nat.add_mod_mod]

def grid (r s t u : Nat) : Nat :=
  (partialGrid r 0 u ||| partialGrid s 1 u ||| partialGrid t 2 u) >>> 193

set_option maxRecDepth 8000 in
theorem grid_bit {p e t u z i j : Nat} (hp : 0 < p) (hp' : p ≤ 193)
    (ht : 613 ≤ p * t) (ht' : p * t ≤ 900) (hu : u < 2 ^ p)
    (hi : i < 228) (hj : j < 228) (hz : z < p)
    (hit : u.testBit ((i + z + e*j) % p) = true) :
    (grid (unitGrid p e t 0) (unitGrid p e t 1) (unitGrid p e t 2) u >>> z).testBit
      (420*j + i) = true := by
  rw [grid, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show z + (420*j+i) = 420*j + (i + z) by omega,
    Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
  have hq : i + z < 420 := by omega
  have hj' : j / 3 < 76 := by omega
  have hh : ∀ d, j = 3 * (j / 3) + d →
      (partialGrid (unitGrid p e t d) d u).testBit (193 + (420*j + (i+z))) = true := by
    intro d h
    have heq := partial_bit (e := e) (d := d) hp hp' ht ht' hu hq hj'
    rw [← h] at heq
    exact heq.trans hit
  have hmod := Nat.mod_add_div j 3
  have hlt := Nat.mod_lt j (by decide : 0 < 3)
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h|h|h
  · exact Or.inl (Or.inl (hh 0 (by omega)))
  · exact Or.inl (Or.inr (hh 1 (by omega)))
  · exact Or.inr (hh 2 (by omega))

def start : Nat :=
  G33.tile (2 ^ 228 - 1) 420 8 &&& (2 ^ (420 * 228) - 1)

theorem start_bit {i j : Nat} (hi : i < 228) (hj : j < 228) :
    start.testBit (420*j + i) = true := by
  rw [start,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one]
  refine ⟨G33.readTile ?_ (by omega),decide_eq_true (by omega)⟩
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : i < 420),Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

end QSG
