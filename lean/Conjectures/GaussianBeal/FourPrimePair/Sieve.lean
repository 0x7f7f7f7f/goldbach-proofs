import Conjectures.GaussianBeal.FourPrimePair.Grid
import Conjectures.GaussianBeal.FourFiveLarge.Box

/- For the equal sevens we enumerate z = c - b. For higher exponents
we enumerate z = c. The same residue test covers both choices. -/
namespace Gaussian47
open G45Large.Box (fourthList fourthBit)

def rhs (r : ℕ) (z b : GaussianInt) : GaussianInt := if r = 7 then z + b else z

def base (r u v : ℕ) : ℕ := if r = 7 then u + v else u

def residue (p q r u v : ℕ) : Bool :=
  (fourthList p p).testBit ((base r u v ^ r % p + p - v ^ q % p) % p)

theorem residue_of {p e q r : ℕ} (hp : 0 < p) (he : (e*e+1) % p = 0)
    {a b z : GaussianInt} (eqn : a ^ 4 + b ^ q = rhs r z b ^ r) :
    residue p q r (G33.val p e z) (G33.val p e b) = true := by
  have E : (G33.val p e a ^ 4 + G33.val p e b ^ q) % p =
      base r (G33.val p e z) (G33.val p e b) ^ r % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    have h := congrArg (G33.evalHom he) eqn
    by_cases hr : r = 7 <;>
      simpa only [rhs, base, hr, ↓reduceIte, Nat.cast_add, Nat.cast_pow, G33.cast_val hp he,
        map_add, map_pow] using h
  unfold residue
  rw [G33.res_sub hp E]
  exact fourthBit (G33.val_lt hp _ _)

def residues (p q r u : ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => residues p q r u v ||| (if residue p q r u v then 1 <<< v else 0)

theorem residues_bit {p q r u v t : ℕ} (hv : v < t) (h : residue p q r u v = true) :
    (residues p q r u t).testBit v = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [residues, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with h' | h'
    · subst t
      right
      simp [h, Nat.shiftLeft_eq]
    · exact Or.inl (ih h')

/- Place the quartic residues in one column of a square bit matrix.
Shifting this column by v rows to the power q, then by v bits, marks
precisely the possible sums for a fixed residue v of b. -/
def spread (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => spread p j ||| (1 <<< (p * (j^4 % p)))

theorem spread_bit {p i n : ℕ} (hi : i < n) :
    (spread p n).testBit (p * (i^4 % p)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i = n
    · right
      simp [h, Nat.shiftLeft_eq]
    · exact Or.inl (ih (by omega))

def matrix (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => matrix p q v ||| (spread p p <<< (p * (v^q % p) + v))

theorem matrix_bit {p q n i v : ℕ} (hi : i < p) (hv : v < n) :
    (matrix p q n).testBit (p * (i^4 % p + v^q % p) + v) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [matrix, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : v = n
    · subst n
      right
      rw [Nat.testBit_shiftLeft, Nat.mul_add]
      simp only [show p * (v ^ q % p) + v ≤ p * (i^4 % p) + p * (v^q % p) + v by omega,
        decide_true, Bool.true_and]
      rw [show p * (i^4 % p) + p * (v^q % p) + v - (p * (v^q % p) + v) = p * (i^4 % p) by omega]
      exact spread_bit hi
    · exact Or.inl (ih (by omega))

def lookup (p q u : ℕ) : ℕ :=
  let t := matrix p q p
  (t ||| (t >>> (p*p))) >>> (p*u)

theorem lookup_bit {p q i v u : ℕ} (hi : i < p) (hv : v < p)
    (he : (i^4 + v^q) % p = u) : (lookup p q u).testBit v = true := by
  have h := matrix_bit (q := q) (n := p) hi hv
  unfold lookup
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
  rw [Nat.add_mod] at he
  rcases lt_or_ge (i^4 % p + v^q % p) p with lt|ge
  · rw [Nat.mod_eq_of_lt lt] at he
    rw [← he]
    exact Or.inl h
  · have hp : 0 < p := by omega
    have ha := Nat.mod_lt (i^4) hp
    have hb := Nat.mod_lt (v^q) hp
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)] at he
    right
    rw [show p * p + (p*u + v) = p * (i^4 % p + v^q % p) + v by
      rw [show i^4 % p + v^q % p = p+u by omega, Nat.mul_add]; omega]
    exact h

def mask (q r : ℕ) (z : GaussianInt) (g : Gate) :=
  (if r = 7 then residues g.p q r (G33.val g.p g.e z) g.p
    else lookup g.p q (G33.val g.p g.e z ^ r % g.p)) % (2 ^ g.p)

def pos (b : GaussianInt) := (b.im + 163).toNat * 600 + 88 + (b.re + 163).toNat

theorem mask_bit {q r : ℕ} {a b z : GaussianInt} (hb : b.norm.natAbs ≤ 26880)
    (eqn : a ^ 4 + b ^ q = rhs r z b ^ r) {g : Gate} (hg : GateOK g = true) :
    (G0 g * mask q r z g).testBit (pos b) = true := by
  obtain ⟨hr,hr',hi,hi'⟩ := b_box hb
  have lt : mask q r z g < 2 ^ g.p := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold pos
  rw [gate_bit hg lt (by omega) (by omega)]
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, hs⟩, _⟩, _⟩, _⟩, _⟩ := hg
  have hv := G33.val_shift_by (p := g.p) (e := g.e) (k := 163) hp (b := b)
    (by push_cast; omega) (by push_cast; omega)
  push_cast at hv
  rw [hs, ← hv, mask, Nat.testBit_mod_two_pow]
  have hl := G33.val_lt hp g.e b
  simp only [hl, decide_true, Bool.true_and]
  split
  · exact residues_bit hl (residue_of hp he eqn)
  · rename_i hr7
    rw [rhs, if_neg hr7] at eqn
    exact lookup_bit (G33.val_lt hp g.e a) hl (G33.reduce_pow hp he eqn)

def run (q r : ℕ) (z : GaussianInt) : List Gate → ℕ → ℕ
  | [], s => s
  | g :: gs, s =>
    if s == 0 then 0 else run q r z gs (s &&& (G0 g * mask q r z g))

theorem run_bit {q r : ℕ} {a b z : GaussianInt} (hb : b.norm.natAbs ≤ 26880)
    (eqn : a ^ 4 + b ^ q = rhs r z b ^ r) {gs : List Gate} (ok : gs.all GateOK = true)
    {s : ℕ} (h : s.testBit (pos b) = true) : (run q r z gs s).testBit (pos b) = true := by
  induction gs generalizing s with
  | nil => exact h
  | cons g gs ih =>
    have hn : s ≠ 0 := by intro e; simp [e] at h
    rw [run, if_neg (by simpa using hn)]
    rw [List.all_cons, Bool.and_eq_true] at ok
    apply ih ok.2
    rw [Nat.testBit_and, h, mask_bit hb eqn ok.1, Bool.true_and]

end Gaussian47
