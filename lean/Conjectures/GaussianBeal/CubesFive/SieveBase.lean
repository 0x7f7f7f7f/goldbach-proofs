import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Basic

/-! Adapt the verified comb construction from GaussianBeal.QuinticSevenInner.Base
and the residue projection from GaussianBeal.ResidualNineteen.FinalStep.
Here each bit encodes a possible factor e in a box of side 1099.
A gate projects both factors using i ↦ j in ZMod p. -/

namespace CubesFive.Scan

def spanB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && spanB f start n

theorem readSpan {f : Nat → Bool} {l n i : Nat}
    (h : spanB f l n = true) (hl : l ≤ i) (hu : i < l+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanB,Bool.and_eq_true] at h
    by_cases he : i = l+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def sqList (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sqList p k ||| (1 <<< (k^2 % p))

theorem sqBit {i p n : Nat} (hi : i < n) :
    (sqList p n).testBit (i^2 % p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sqList,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i = n
    · right
      rw [h,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      simp
    · exact Or.inl (ih (by omega))

theorem res_sub {u v w p : Nat} (hp : 0 < p) (h : (u+v) % p = w) :
    (w+p-v % p) % p = u % p := by
  rw [Nat.add_mod] at h
  have hu := Nat.mod_lt u hp
  have hv := Nat.mod_lt v hp
  by_cases ht : u % p+v % p < p
  · rw [Nat.mod_eq_of_lt ht] at h
    rw [show w+p-v % p=u % p+p by omega,Nat.add_mod_right,Nat.mod_mod]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
    rw [show w+p-v % p=u % p by omega,Nat.mod_mod]

def val (p e : ℕ) (z : GaussianInt) : ℕ :=
  ((z.re + (e : ℤ) * z.im) % (p : ℤ)).toNat

theorem val_eq {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z = ((z.re : ZMod p) + (e : ZMod p) * (z.im : ZMod p)).val := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  unfold val
  rw [← ZMod.val_intCast (n := p)]
  simp only [Int.toNat_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem val_lt {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z < p := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp]
  exact ZMod.val_lt _

def evalHom {p e : ℕ} (he : (e * e + 1) % p = 0) : GaussianInt →+* ZMod p :=
  Zsqrtd.lift ⟨(e : ZMod p), by
    rw [Int.cast_neg, Int.cast_one, eq_neg_iff_add_eq_zero]
    have hz := (ZMod.natCast_eq_zero_iff (e * e + 1) p).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hz⟩

theorem cast_val {p e : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    (z : GaussianInt) : (val p e z : ZMod p) = evalHom he z := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp, ZMod.natCast_zmod_val, mul_comm (e : ZMod p)]; rfl

theorem val_natCast {p e x y : ℕ} (hp : 0 < p) {c : GaussianInt}
    (hx : c.re = (x : ℤ)) (hy : c.im = (y : ℤ)) :
    val p e c = (x + e * y) % p := by
  rw [val_eq hp, ← ZMod.val_natCast p]
  simp only [hx, hy, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]

theorem val_shift_by {p e k : ℕ} (hp : 0 < p) {b : GaussianInt}
    (hr : -(k : ℤ) ≤ b.re) (hi : -(k : ℤ) ≤ b.im) :
    val p e b = ((b.re + (k : ℤ)).toNat + e * (b.im + (k : ℤ)).toNat +
      (p - ((1 + e) * k) % p)) % p := by
  have shift (x : ℤ) (hx : -(k : ℤ) ≤ x) :
      ((x + (k : ℤ)).toNat : ZMod p) = (x : ZMod p) + (k : ZMod p) := by
    have hn : 0 ≤ x + (k : ℤ) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_add, Int.cast_natCast]
  rw [val_eq hp, ← ZMod.val_natCast p]
  apply congrArg ZMod.val
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, shift b.re hr, shift b.im hi,
    Nat.cast_sub (Nat.mod_lt ((1 + e) * k) hp).le, ZMod.natCast_self, ZMod.natCast_mod]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

structure Gate where
  p : Nat
  e : Nat
  s : Nat
  kd : Nat
  T : Nat
  inv : Nat
  t0 : Nat
  t1 : Nat

def rj (p e s j : Nat) : Nat := (192 + p - (e * j + s) % p) % p

def blockF (p e s : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => blockF p e s j + (1 <<< (j * 1628 + rj p e s j))

def rowsD (p B : Nat) : Nat → Nat
  | 0 => B
  | k + 1 => rowsD p B k + (rowsD p B k <<< (p * 2 ^ k * 1628))

def combL (p : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (combL p t <<< p) + 1

def G0 (g : Gate) : Nat :=
  (rowsD g.p (blockF g.p g.e g.s g.p) g.kd &&& (2 ^ (1099 * 1628) - 1)) * combL g.p g.T

def growV : Nat → Nat → Nat → Nat
  | F, _, 0 => F
  | F, R, n + 1 => growV (F ||| (F <<< (R * 1628))) (2 * R) n

def valid : Nat := growV ((2 ^ 1099 - 1) <<< 192) 1 11

def GateOK (g : Gate) : Bool :=
  decide (0 < g.p) && (g.e * g.e + 1) % g.p == 0 && g.s == g.p - ((1 + g.e) * 549) % g.p &&
    decide (1099 ≤ g.p * 2 ^ g.kd) && decide (192 + 1099 ≤ g.T * g.p) &&
    decide (g.T * g.p + g.p ≤ 1629) && decide (g.p ≤ 193)

/-! ### Comb tiling -/

theorem comb_spec (p T n : Nat) (hn : n < 2 ^ p) :
    (∀ w, w < T * p → (combL p T * n).testBit w = n.testBit (w % p)) ∧
      combL p T * n < 2 ^ (T * p) := by
  induction T with
  | zero => simp [combL]
  | succ T ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrw : combL p (T + 1) * n = 2 ^ p * (combL p T * n) + n := by
      simp only [combL, Nat.shiftLeft_eq]; ring
    have hTp : (T + 1) * p = T * p + p := by ring
    rw [hrw]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [Nat.testBit_two_pow_mul_add _ hn]
      by_cases hwp : w < p
      · simp [hwp, Nat.mod_eq_of_lt hwp]
      · simp only [hwp, ite_false]
        have hle : p ≤ w := Nat.le_of_not_lt hwp
        rw [ih1 (w - p) (by omega), Nat.mod_eq_sub_mod hle]
    · have h3 : 2 ^ ((T + 1) * p) = 2 ^ p * 2 ^ (T * p) := by
        rw [← Nat.pow_add]; congr 1; ring
      rw [h3]
      have h4 : combL p T * n + 1 ≤ 2 ^ (T * p) := ih2
      calc 2 ^ p * (combL p T * n) + n < 2 ^ p * (combL p T * n) + 2 ^ p :=
            Nat.add_lt_add_left hn _
        _ = 2 ^ p * (combL p T * n + 1) := by ring
        _ ≤ 2 ^ p * 2 ^ (T * p) := Nat.mul_le_mul_left _ h4

/-! ### Row blocks -/

def RowsProp (p e s R J X : Nat) : Prop :=
  (∀ j w, j < J → w < 1629 - p →
      (R * X).testBit (j * 1628 + rj p e s j + w) = X.testBit w) ∧
    R * X < 2 ^ (J * 1628)

theorem rj_lt {p e s j : Nat} (hp : 0 < p) : rj p e s j < p := Nat.mod_lt _ hp

theorem rj_period (p e s j k : Nat) : rj p e s (j + p * k) = rj p e s j := by
  unfold rj
  have : (e * (j + p * k) + s) % p = (e * j + s) % p := by
    have h : e * (j + p * k) + s = e * j + s + p * (e * k) := by ring
    rw [h, Nat.add_mul_mod_self_left]
  rw [this]

theorem block_spec {p e s X : Nat} (hp : 0 < p) (hpP : p ≤ 193) (hX : X < 2 ^ (1629 - p)) :
    ∀ J, RowsProp p e s (blockF p e s J) J X := by
  intro J
  induction J with
  | zero => simp [RowsProp, blockF]
  | succ J ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrlJ := rj_lt (e := e) (s := s) (j := J) hp
    have hA : blockF p e s J * X < 2 ^ (J * 1628 + rj p e s J) :=
      lt_of_lt_of_le ih2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hrw : blockF p e s (J + 1) * X =
        2 ^ (J * 1628 + rj p e s J) * X + blockF p e s J * X := by
      simp only [blockF, Nat.shiftLeft_eq, Nat.one_mul]; ring
    refine ⟨?_, ?_⟩
    · intro j w hj hw
      rw [hrw, Nat.testBit_two_pow_mul_add _ hA]
      by_cases hjJ : j < J
      · have hrl := rj_lt (e := e) (s := s) (j := j) hp
        have hlt : j * 1628 + rj p e s j + w < J * 1628 + rj p e s J := by omega
        simp only [hlt, ite_true]
        exact ih1 j w hjJ hw
      · have hjeq : j = J := by omega
        subst hjeq
        have hge : ¬ (j * 1628 + rj p e s j + w < j * 1628 + rj p e s j) := by omega
        simp only [hge, ite_false]
        congr 1
        omega
    · rw [hrw]
      have hX' : X + 1 ≤ 2 ^ (1629 - p) := hX
      have h1 : 2 ^ (J * 1628 + rj p e s J) * X + 2 ^ (J * 1628 + rj p e s J) ≤
          2 ^ ((J + 1) * 1628) := by
        calc 2 ^ (J * 1628 + rj p e s J) * X + 2 ^ (J * 1628 + rj p e s J) =
              2 ^ (J * 1628 + rj p e s J) * (X + 1) := by ring
          _ ≤ 2 ^ (J * 1628 + rj p e s J) * 2 ^ (1629 - p) := Nat.mul_le_mul_left _ hX'
          _ = 2 ^ (J * 1628 + rj p e s J + (1629 - p)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((J + 1) * 1628) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem rows_spec {p e s X : Nat} (hp : 0 < p) (hpP : p ≤ 193) (hX : X < 2 ^ (1629 - p)) :
    ∀ k, RowsProp p e s (rowsD p (blockF p e s p) k) (p * 2 ^ k) X := by
  intro k
  induction k with
  | zero => simpa [rowsD] using block_spec (e := e) (s := s) hp hpP hX p
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hA : rowsD p (blockF p e s p) k * X < 2 ^ (p * 2 ^ k * 1628) := ih2
    have hrw : rowsD p (blockF p e s p) (k + 1) * X =
        2 ^ (p * 2 ^ k * 1628) * (rowsD p (blockF p e s p) k * X) +
          rowsD p (blockF p e s p) k * X := by
      simp only [rowsD, Nat.shiftLeft_eq]; ring
    have h2k : p * 2 ^ (k + 1) = p * 2 ^ k + p * 2 ^ k := by ring
    refine ⟨?_, ?_⟩
    · intro j w hj hw
      rw [hrw, Nat.testBit_two_pow_mul_add _ hA]
      have hrl := rj_lt (e := e) (s := s) (j := j) hp
      by_cases hjk : j < p * 2 ^ k
      · have hlt : j * 1628 + rj p e s j + w < p * 2 ^ k * 1628 := by omega
        simp only [hlt, ite_true]
        exact ih1 j w hjk hw
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + p * 2 ^ k := ⟨j - p * 2 ^ k, by omega⟩
        have hper := rj_period p e s j' (2 ^ k)
        have hj' : j' < p * 2 ^ k := by omega
        have heq : (j' + p * 2 ^ k) * 1628 + rj p e s (j' + p * 2 ^ k) + w =
            p * 2 ^ k * 1628 + (j' * 1628 + rj p e s j' + w) := by
          rw [hper]; ring
        rw [heq]
        have hge : ¬ (p * 2 ^ k * 1628 + (j' * 1628 + rj p e s j' + w) < p * 2 ^ k * 1628) := by
          omega
        simp only [hge, ite_false, Nat.add_sub_cancel_left]
        exact ih1 j' w hj' hw
    · rw [hrw]
      have h2e : p * 2 ^ (k + 1) * 1628 = p * 2 ^ k * 1628 + p * 2 ^ k * 1628 := by ring
      have h2 : 2 ^ (p * 2 ^ (k + 1) * 1628) = 2 ^ (p * 2 ^ k * 1628) * 2 ^ (p * 2 ^ k * 1628) := by
        rw [h2e, Nat.pow_add]
      rw [h2]
      have hA' : rowsD p (blockF p e s p) k * X + 1 ≤ 2 ^ (p * 2 ^ k * 1628) := hA
      calc 2 ^ (p * 2 ^ k * 1628) * (rowsD p (blockF p e s p) k * X) +
            rowsD p (blockF p e s p) k * X <
            2 ^ (p * 2 ^ k * 1628) * (rowsD p (blockF p e s p) k * X) +
              2 ^ (p * 2 ^ k * 1628) := Nat.add_lt_add_left hA _
        _ = 2 ^ (p * 2 ^ k * 1628) * (rowsD p (blockF p e s p) k * X + 1) := by ring
        _ ≤ 2 ^ (p * 2 ^ k * 1628) * 2 ^ (p * 2 ^ k * 1628) := Nat.mul_le_mul_left _ hA'

/-! ### Phase arithmetic -/

theorem phase_mod {p e s i j : Nat} (hp : 0 < p) (hpO : p ≤ 193) :
    (192 + i - rj p e s j) % p = (i + e * j + s) % p := by
  unfold rj
  have hup : (e * j + s) % p < p := Nat.mod_lt _ hp
  have key : (i + e * j + s) % p = (i + (e * j + s) % p) % p := by
    rw [Nat.add_assoc, Nat.add_mod_mod]
  rw [key]
  generalize (e * j + s) % p = u at hup ⊢
  have hqp : p ≤ 192 + p - u := by omega
  have hd : 0 < (192 + p - u) / p := Nat.div_pos hqp hp
  have hdecomp := Nat.mod_add_div (192 + p - u) p
  obtain ⟨d', hd'⟩ : ∃ d', (192 + p - u) / p = d' + 1 := ⟨(192 + p - u) / p - 1, by omega⟩
  rw [hd', Nat.mul_add, Nat.mul_one] at hdecomp
  have hrl : (192 + p - u) % p < p := Nat.mod_lt _ hp
  generalize (192 + p - u) % p = r at hdecomp hrl ⊢
  have hw : 192 + i - r = (i + u) + p * d' := by
    have h := hdecomp
    generalize p * d' = D at h ⊢
    omega
  rw [hw, Nat.add_mul_mod_self_left]

/-! ### One gate -/

theorem gate_bit {g : Gate} (hg : GateOK g = true) {n i j : Nat} (hn : n < 2 ^ g.p)
    (hi : i < 1099) (hj : j < 1099) :
    (G0 g * n).testBit (j * 1628 + 192 + i) = n.testBit ((i + g.e * j + g.s) % g.p) := by
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, hs⟩, hkd⟩, hT1⟩, hT2⟩, hp341⟩ := hg
  have hc := comb_spec g.p g.T n hn
  have hX : combL g.p g.T * n < 2 ^ (1629 - g.p) :=
    lt_of_lt_of_le hc.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR := rows_spec (e := g.e) (s := g.s) hp hp341 hX g.kd
  set R := rowsD g.p (blockF g.p g.e g.s g.p) g.kd with hRdef
  set X := combL g.p g.T * n with hXdef
  have hz : j * 1628 + 192 + i < 1099 * 1628 := by omega
  have hG : G0 g * n = (R % 2 ^ (1099 * 1628)) * X := by
    simp only [G0, Nat.and_two_pow_sub_one_eq_mod, hRdef, hXdef]; ring
  have hmod : ((R % 2 ^ (1099 * 1628)) * X) % 2 ^ (1099 * 1628) = (R * X) % 2 ^ (1099 * 1628) :=
    Nat.mod_mul_mod _ _ _
  have hbit : (G0 g * n).testBit (j * 1628 + 192 + i) = (R * X).testBit (j * 1628 + 192 + i) := by
    rw [hG]
    have e1 := Nat.testBit_mod_two_pow ((R % 2 ^ (1099 * 1628)) * X) (1099 * 1628)
      (j * 1628 + 192 + i)
    have e2 := Nat.testBit_mod_two_pow (R * X) (1099 * 1628) (j * 1628 + 192 + i)
    rw [hmod] at e1
    simp only [hz, decide_true, Bool.true_and] at e1 e2
    rw [← e1, e2]
  rw [hbit]
  have hrl := rj_lt (e := g.e) (s := g.s) (j := j) hp
  have hpos : j * 1628 + 192 + i = j * 1628 + rj g.p g.e g.s j + (192 + i - rj g.p g.e g.s j) := by
    omega
  rw [hpos, hR.1 j _ (by omega) (by omega), hc.1 _ (by omega), phase_mod hp hp341]

/-! ### Valid mask -/

theorem growV_spec : ∀ n F R, (∀ j i, j < R → i < 1099 → F.testBit (j * 1628 + 192 + i) = true) →
    ∀ j i, j < R * 2 ^ n → i < 1099 → (growV F R n).testBit (j * 1628 + 192 + i) = true := by
  intro n
  induction n with
  | zero => intro F R h j i hj hi; simp only [growV]; exact h j i (by simpa using hj) hi
  | succ n ih =>
    intro F R h j i hj hi
    simp only [growV]
    apply ih _ (2 * R) _ j i (by rw [Nat.pow_succ] at hj; linarith) hi
    intro j' i' hj' hi'
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hjR : j' < R
    · left; exact h j' i' hjR hi'
    · right
      rw [Nat.testBit_shiftLeft]
      obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + R := ⟨j' - R, by omega⟩
      have h1 : (j'' + R) * 1628 + 192 + i' ≥ R * 1628 := by nlinarith
      have h2 : (j'' + R) * 1628 + 192 + i' - R * 1628 = j'' * 1628 + 192 + i' := by
        rw [Nat.add_mul]; omega
      simp only [h1, decide_true, Bool.true_and, h2]
      exact h j'' i' (by omega) hi'

theorem valid_bit {i j : Nat} (hi : i < 1099) (hj : j < 1099) :
    valid.testBit (j * 1628 + 192 + i) = true := by
  unfold valid
  apply growV_spec 11 _ 1 _ j i (by norm_num; omega) hi
  intro j' i' hj' hi'
  have : j' = 0 := by omega
  subst this
  rw [Nat.testBit_shiftLeft]
  simp only [Nat.zero_mul, Nat.zero_add, ge_iff_le, Nat.le_add_right, decide_true,
    Bool.true_and, Nat.add_sub_cancel_left, Nat.testBit_two_pow_sub_one, hi', decide_true]

/-! ### Soundness of one gate for an actual solution -/

theorem b_box {b : GaussianInt} (hb : b.norm.natAbs ≤ 134217728) :
    -11586 ≤ b.re ∧ b.re ≤ 11586 ∧ -11586 ≤ b.im ∧ b.im ≤ 11586 := by
  have hn : b.norm = b.re * b.re + b.im * b.im := by
    rw [Zsqrtd.norm_def]; ring
  have h0 : 0 ≤ b.norm := by rw [hn]; nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  have h1 : b.norm ≤ 134217728 := by
    have h2 := Int.natAbs_of_nonneg h0
    rw [← h2]; exact_mod_cast hb
  rw [hn] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg b.re, sq_nonneg b.im]

theorem project {r k : Nat} {t d e : GaussianInt}
    (he : t^2 + 3*d^(2*r) = 12*27^k*e^r)
    {p s : Nat} (hp : 0 < p) (hs : (s*s+1) % p=0) :
    (val p s t ^ 2 + 3 * val p s d ^ (2*r)) % p =
    12*27^k*val p s e ^ r % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, cast_val hp hs]
  simpa only [map_add, map_pow, map_mul, map_ofNat] using congrArg (evalHom hs) he

def table (g : Gate) (k d : Nat) : Nat :=
  ((if k=0 then g.t0 else g.t1) >>> (d * g.p)) % (2 ^ g.p)

def shifted (g : Gate) (A B : Nat) := (g.inv * (A+g.e*B)) % g.p

def mask (k x y A B : Nat) (g : Gate) : Nat :=
  let w := table g k ((x+g.e*y) % g.p)
  ((w ||| (w <<< g.p)) >>> shifted g A B) % (2 ^ g.p)

def qtest (g : Gate) (k d v : Nat) : Bool :=
  (sqList g.p g.p).testBit ((12*27^k*((15+15*g.e)*v)^5 % g.p+g.p-3*d^10 % g.p) % g.p)

def certified (g : Gate) : Bool :=
  GateOK g && ((15+15*g.e)*g.inv) % g.p == 1 % g.p &&
    spanB (fun k => spanB (fun d => spanB (fun v =>
      !qtest g k d v || (table g k d).testBit v) 0 g.p) 0 g.p) 0 2

theorem mask_bit {k x y A B : Nat} {g : Gate} (hg : certified g = true) (hk : k ≤ 1)
    {t d e f : GaussianInt} (hx : d.re = x) (hy : d.im = y)
    (hf : e.re = 15*(f.re-f.im)+A) (hg2 : e.im = 15*(f.re+f.im)+B)
    (he : t^2 + 3*d^(2*5) = 12*27^k*e^5) (hr : -549 ≤ f.re) (hi : -549 ≤ f.im) :
    (mask k x y A B g).testBit
       (((f.re+549).toNat + g.e*(f.im+549).toNat + g.s) % g.p) = true := by
  simp only [certified, Bool.and_eq_true,beq_iff_eq] at hg
  obtain ⟨⟨hgo,hinv⟩,hc⟩ := hg
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgo
  obtain ⟨⟨⟨⟨⟨⟨hp,he'⟩,hs⟩,_⟩,_⟩,_⟩,_⟩ := hgo
  let v := val g.p g.e f
  let D := val g.p g.e d
  let V := (v + shifted g A B) % g.p
  have h1 : (val g.p g.e t ^ 2 + 3 * D ^ 10) % g.p =
      12*27^k*((15+15*g.e)*V)^5 % g.p := by
    rw [show (val g.p g.e t ^ 2 + 3 * D ^ 10) % g.p =
      12*27^k*val g.p g.e e ^5 % g.p from project he hp he']
    apply (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp
    have inv : ((15+15*(g.e:ZMod g.p))*g.inv) = 1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff' _ _ g.p).mpr hinv
    have v1 : (val g.p g.e e : ZMod g.p) = (15+15*(g.e:ZMod g.p))*V := by
      letI : NeZero g.p := ⟨Nat.ne_of_gt hp⟩
      unfold V v shifted
      rw [val_eq hp, val_eq hp, ZMod.natCast_zmod_val, hf, hg2]
      simp only [ZMod.natCast_mod, Nat.cast_add,Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      rw [mul_add (15+15*(g.e:ZMod g.p)), ← mul_assoc _ (g.inv:ZMod g.p), inv, one_mul]
      have hi2 := (ZMod.natCast_eq_zero_iff (g.e*g.e+1) g.p).mpr
        (Nat.dvd_of_mod_eq_zero he')
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hi2
      linear_combination -15*(f.im : ZMod g.p)*hi2
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, v1]
  have h2 := res_sub hp h1
  have h3 : (sqList g.p g.p).testBit (val g.p g.e t ^ 2 % g.p) = true :=
    sqBit (val_lt hp _ _)
  rw [← h2] at h3
  have hd := val_natCast (e := g.e) hp hx hy
  have hv := val_shift_by (p := g.p) (e := g.e) (k := 549) hp (b := f)
    (by push_cast; omega) (by push_cast; omega)
  push_cast at hv
  rw [← hs] at hv
  rw [← hv,mask,← hd,Nat.testBit_mod_two_pow,Bool.and_eq_true]
  have hck := readSpan hc (Nat.zero_le k) (by omega)
  have hdlt : D < g.p := val_lt hp _ _
  have hvlt : v < g.p := val_lt hp _ _
  have hdelta : shifted g A B < g.p := Nat.mod_lt _ hp
  have hcd := readSpan hck (Nat.zero_le D) (by omega)
  have hcl := readSpan hcd (Nat.zero_le V) (by rw [Nat.zero_add]; exact Nat.mod_lt _ hp)
  have hq : qtest g k D V = true := h3
  simp only [hq,Bool.not_true,Bool.false_or] at hcl
  refine ⟨decide_eq_true hvlt,?_⟩
  change (((table g k D ||| (table g k D <<< g.p)) >>> shifted g A B)).testBit v = true
  rw [Nat.testBit_shiftRight, Nat.testBit_or,Bool.or_eq_true]
  unfold V at hcl
  by_cases hh : v+shifted g A B < g.p
  · left
    rw [Nat.mod_eq_of_lt hh] at hcl
    simpa only [Nat.add_comm] using hcl
  · right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
    rw [Nat.mod_eq_sub_mod (by omega : g.p ≤ v+shifted g A B),
      Nat.mod_eq_of_lt (by omega)] at hcl
    exact ⟨decide_eq_true (by omega), by simpa only [Nat.add_comm] using hcl⟩

def sieveN (k x y A B : Nat) : List Gate → Nat → Nat
  | [], _ => valid
  | _ :: _, 0 => valid
  | g :: gs, n+1 => (G0 g * mask k x y A B g) &&& sieveN k x y A B gs n

theorem sieve_bit {k x y A B : Nat} {gs : List Gate} (hgs : gs.all certified = true) (hk : k ≤ 1)
    {t d e f : GaussianInt} (hx : d.re = x) (hy : d.im = y)
    (hf : e.re = 15*(f.re-f.im)+A) (hg2 : e.im = 15*(f.re+f.im)+B)
    (he : t^2 + 3*d^(2*5) = 12*27^k*e^5)
    (hr : -549 ≤ f.re) (hr' : f.re ≤ 549) (hi : -549 ≤ f.im) (hi' : f.im ≤ 549)
    (n : Nat) :
    (sieveN k x y A B gs n).testBit
      ((f.im+549).toNat * 1628 + 192 + (f.re+549).toNat) = true := by
  induction gs generalizing n with
  | nil => simp only [sieveN]; exact valid_bit (by omega) (by omega)
  | cons g gs ih =>
    cases n with
    | zero => simp only [sieveN]; exact valid_bit (by omega) (by omega)
    | succ n =>
      simp only [sieveN, Nat.testBit_and, Bool.and_eq_true]
      simp only [List.all_cons, Bool.and_eq_true] at hgs
      refine ⟨?_, ih hgs.2 n⟩
      have hmn : mask k x y A B g < 2^g.p := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hg := hgs.1
      simp only [certified, Bool.and_eq_true] at hg
      rw [gate_bit hg.1.1 hmn (by omega) (by omega)]
      exact mask_bit hgs.1 hk hx hy hf hg2 he hr hi

end CubesFive.Scan
