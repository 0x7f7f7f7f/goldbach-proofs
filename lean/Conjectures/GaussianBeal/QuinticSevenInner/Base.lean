import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# Full-box kernel sieve for `a^3 + b^5 = c^7`, box `|Re b|, |Im b| ≤ 1351`

Own library.  The box of `b` is laid out as one natural number: `b = (i-1351) + (j-1351) i`
sits at bit `j * 3706 + 340 + i` (`i, j < 2703`).  For a gate `(p, e)` (`e^2 = -1 mod p`) the
allowed residues of `b` form a `p`-bit mask `n`; the full-box mask is `G0 g * n`, where `G0 g`
has in row `j` a comb of teeth every `p` bits starting at offset `rj`.  The product has no
carries, so its bits are the tiled mask.  From the merged library we use only the residue
maps `G33.val`, `G33.reduce_pow`, `G33.val_shift_by`, `G33.val_natCast`, `G33.val_lt`,
`G33.res_sub`, `G33.cubeList`/`G33.cubeBit`, `G33.spanB`/`G33.readSpan` and `G33.block`.
-/

namespace QSI

structure Gate where
  p : Nat
  e : Nat
  s : Nat
  kd : Nat
  T : Nat
  tab : Nat

def rj (p e s j : Nat) : Nat := (340 + p - (e * j + s) % p) % p

def blockF (p e s : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => blockF p e s j + (1 <<< (j * 3706 + rj p e s j))

def rowsD (p B : Nat) : Nat → Nat
  | 0 => B
  | k + 1 => rowsD p B k + (rowsD p B k <<< (p * 2 ^ k * 3706))

def combL (p : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (combL p t <<< p) + 1

def G0 (g : Gate) : Nat :=
  (rowsD g.p (blockF g.p g.e g.s g.p) g.kd &&& (2 ^ (2703 * 3706) - 1)) * combL g.p g.T

def mask (g : Gate) (x y : Nat) : Nat :=
  (g.tab >>> ((((x + g.e * y) % g.p) ^ 7 % g.p) * g.p)) % 2 ^ g.p

def growV : Nat → Nat → Nat → Nat
  | F, _, 0 => F
  | F, R, n + 1 => growV (F ||| (F <<< (R * 3706))) (2 * R) n

def valid : Nat := growV ((2 ^ 2703 - 1) <<< 340) 1 12

def sieveN (x y : Nat) : List Gate → Nat → Nat
  | [], _ => valid
  | _ :: _, 0 => valid
  | g :: gs, n + 1 => (G0 g * mask g x y) &&& sieveN x y gs n

def GateOK (g : Gate) : Bool :=
  decide (0 < g.p) && (g.e * g.e + 1) % g.p == 0 && g.s == g.p - ((1 + g.e) * 1351) % g.p &&
    decide (2703 ≤ g.p * 2 ^ g.kd) && decide (340 + 2703 ≤ g.T * g.p) &&
    decide (g.T * g.p + g.p ≤ 3707) && decide (g.p ≤ 341)

def TabGood (p tab : Nat) : Prop :=
  ∀ C v, C < p → v < p → (G33.cubeList p p).testBit ((C + p - v ^ 5 % p) % p) = true →
    ((tab >>> (C * p)) % 2 ^ p).testBit v = true

def tabB (p tab : Nat) : Bool :=
  G33.spanB (fun C => G33.spanB (fun v =>
    !(G33.cubeList p p).testBit ((C + p - v ^ 5 % p) % p) ||
      ((tab >>> (C * p)) % 2 ^ p).testBit v) 0 p) 0 p

theorem tabGood_of {p tab : Nat} (h : tabB p tab = true) : TabGood p tab := by
  intro C v hC hv hc
  have h1 := G33.readSpan h (Nat.zero_le C) (by omega)
  have h2 := G33.readSpan h1 (Nat.zero_le v) (by omega)
  simp only [hc, Bool.not_true, Bool.false_or] at h2
  exact h2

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
  (∀ j w, j < J → w < 3707 - p →
      (R * X).testBit (j * 3706 + rj p e s j + w) = X.testBit w) ∧
    R * X < 2 ^ (J * 3706)

theorem rj_lt {p e s j : Nat} (hp : 0 < p) : rj p e s j < p := Nat.mod_lt _ hp

theorem rj_period (p e s j k : Nat) : rj p e s (j + p * k) = rj p e s j := by
  unfold rj
  have : (e * (j + p * k) + s) % p = (e * j + s) % p := by
    have h : e * (j + p * k) + s = e * j + s + p * (e * k) := by ring
    rw [h, Nat.add_mul_mod_self_left]
  rw [this]

theorem block_spec {p e s X : Nat} (hp : 0 < p) (hpP : p ≤ 341) (hX : X < 2 ^ (3707 - p)) :
    ∀ J, RowsProp p e s (blockF p e s J) J X := by
  intro J
  induction J with
  | zero => simp [RowsProp, blockF]
  | succ J ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrlJ := rj_lt (e := e) (s := s) (j := J) hp
    have hA : blockF p e s J * X < 2 ^ (J * 3706 + rj p e s J) :=
      lt_of_lt_of_le ih2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hrw : blockF p e s (J + 1) * X =
        2 ^ (J * 3706 + rj p e s J) * X + blockF p e s J * X := by
      simp only [blockF, Nat.shiftLeft_eq, Nat.one_mul]; ring
    refine ⟨?_, ?_⟩
    · intro j w hj hw
      rw [hrw, Nat.testBit_two_pow_mul_add _ hA]
      by_cases hjJ : j < J
      · have hrl := rj_lt (e := e) (s := s) (j := j) hp
        have hlt : j * 3706 + rj p e s j + w < J * 3706 + rj p e s J := by omega
        simp only [hlt, ite_true]
        exact ih1 j w hjJ hw
      · have hjeq : j = J := by omega
        subst hjeq
        have hge : ¬ (j * 3706 + rj p e s j + w < j * 3706 + rj p e s j) := by omega
        simp only [hge, ite_false]
        congr 1
        omega
    · rw [hrw]
      have hX' : X + 1 ≤ 2 ^ (3707 - p) := hX
      have h1 : 2 ^ (J * 3706 + rj p e s J) * X + 2 ^ (J * 3706 + rj p e s J) ≤
          2 ^ ((J + 1) * 3706) := by
        calc 2 ^ (J * 3706 + rj p e s J) * X + 2 ^ (J * 3706 + rj p e s J) =
              2 ^ (J * 3706 + rj p e s J) * (X + 1) := by ring
          _ ≤ 2 ^ (J * 3706 + rj p e s J) * 2 ^ (3707 - p) := Nat.mul_le_mul_left _ hX'
          _ = 2 ^ (J * 3706 + rj p e s J + (3707 - p)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((J + 1) * 3706) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem rows_spec {p e s X : Nat} (hp : 0 < p) (hpP : p ≤ 341) (hX : X < 2 ^ (3707 - p)) :
    ∀ k, RowsProp p e s (rowsD p (blockF p e s p) k) (p * 2 ^ k) X := by
  intro k
  induction k with
  | zero => simpa [rowsD] using block_spec (e := e) (s := s) hp hpP hX p
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hA : rowsD p (blockF p e s p) k * X < 2 ^ (p * 2 ^ k * 3706) := ih2
    have hrw : rowsD p (blockF p e s p) (k + 1) * X =
        2 ^ (p * 2 ^ k * 3706) * (rowsD p (blockF p e s p) k * X) +
          rowsD p (blockF p e s p) k * X := by
      simp only [rowsD, Nat.shiftLeft_eq]; ring
    have h2k : p * 2 ^ (k + 1) = p * 2 ^ k + p * 2 ^ k := by ring
    refine ⟨?_, ?_⟩
    · intro j w hj hw
      rw [hrw, Nat.testBit_two_pow_mul_add _ hA]
      have hrl := rj_lt (e := e) (s := s) (j := j) hp
      by_cases hjk : j < p * 2 ^ k
      · have hlt : j * 3706 + rj p e s j + w < p * 2 ^ k * 3706 := by omega
        simp only [hlt, ite_true]
        exact ih1 j w hjk hw
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + p * 2 ^ k := ⟨j - p * 2 ^ k, by omega⟩
        have hper := rj_period p e s j' (2 ^ k)
        have hj' : j' < p * 2 ^ k := by omega
        have heq : (j' + p * 2 ^ k) * 3706 + rj p e s (j' + p * 2 ^ k) + w =
            p * 2 ^ k * 3706 + (j' * 3706 + rj p e s j' + w) := by
          rw [hper]; ring
        rw [heq]
        have hge : ¬ (p * 2 ^ k * 3706 + (j' * 3706 + rj p e s j' + w) < p * 2 ^ k * 3706) := by
          omega
        simp only [hge, ite_false, Nat.add_sub_cancel_left]
        exact ih1 j' w hj' hw
    · rw [hrw]
      have h2e : p * 2 ^ (k + 1) * 3706 = p * 2 ^ k * 3706 + p * 2 ^ k * 3706 := by ring
      have h2 : 2 ^ (p * 2 ^ (k + 1) * 3706) = 2 ^ (p * 2 ^ k * 3706) * 2 ^ (p * 2 ^ k * 3706) := by
        rw [h2e, Nat.pow_add]
      rw [h2]
      have hA' : rowsD p (blockF p e s p) k * X + 1 ≤ 2 ^ (p * 2 ^ k * 3706) := hA
      calc 2 ^ (p * 2 ^ k * 3706) * (rowsD p (blockF p e s p) k * X) +
            rowsD p (blockF p e s p) k * X <
            2 ^ (p * 2 ^ k * 3706) * (rowsD p (blockF p e s p) k * X) +
              2 ^ (p * 2 ^ k * 3706) := Nat.add_lt_add_left hA _
        _ = 2 ^ (p * 2 ^ k * 3706) * (rowsD p (blockF p e s p) k * X + 1) := by ring
        _ ≤ 2 ^ (p * 2 ^ k * 3706) * 2 ^ (p * 2 ^ k * 3706) := Nat.mul_le_mul_left _ hA'

/-! ### Phase arithmetic -/

theorem phase_mod {p e s i j : Nat} (hp : 0 < p) (hpO : p ≤ 341) :
    (340 + i - rj p e s j) % p = (i + e * j + s) % p := by
  unfold rj
  have hup : (e * j + s) % p < p := Nat.mod_lt _ hp
  have key : (i + e * j + s) % p = (i + (e * j + s) % p) % p := by
    rw [Nat.add_assoc, Nat.add_mod_mod]
  rw [key]
  generalize (e * j + s) % p = u at hup ⊢
  have hqp : p ≤ 340 + p - u := by omega
  have hd : 0 < (340 + p - u) / p := Nat.div_pos hqp hp
  have hdecomp := Nat.mod_add_div (340 + p - u) p
  obtain ⟨d', hd'⟩ : ∃ d', (340 + p - u) / p = d' + 1 := ⟨(340 + p - u) / p - 1, by omega⟩
  rw [hd', Nat.mul_add, Nat.mul_one] at hdecomp
  have hrl : (340 + p - u) % p < p := Nat.mod_lt _ hp
  generalize (340 + p - u) % p = r at hdecomp hrl ⊢
  have hw : 340 + i - r = (i + u) + p * d' := by
    have h := hdecomp
    generalize p * d' = D at h ⊢
    omega
  rw [hw, Nat.add_mul_mod_self_left]

/-! ### One gate -/

theorem gate_bit {g : Gate} (hg : GateOK g = true) {n i j : Nat} (hn : n < 2 ^ g.p)
    (hi : i < 2703) (hj : j < 2703) :
    (G0 g * n).testBit (j * 3706 + 340 + i) = n.testBit ((i + g.e * j + g.s) % g.p) := by
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, hs⟩, hkd⟩, hT1⟩, hT2⟩, hp341⟩ := hg
  have hc := comb_spec g.p g.T n hn
  have hX : combL g.p g.T * n < 2 ^ (3707 - g.p) :=
    lt_of_lt_of_le hc.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR := rows_spec (e := g.e) (s := g.s) hp hp341 hX g.kd
  set R := rowsD g.p (blockF g.p g.e g.s g.p) g.kd with hRdef
  set X := combL g.p g.T * n with hXdef
  have hz : j * 3706 + 340 + i < 2703 * 3706 := by omega
  have hG : G0 g * n = (R % 2 ^ (2703 * 3706)) * X := by
    simp only [G0, Nat.and_two_pow_sub_one_eq_mod, hRdef, hXdef]; ring
  have hmod : ((R % 2 ^ (2703 * 3706)) * X) % 2 ^ (2703 * 3706) = (R * X) % 2 ^ (2703 * 3706) :=
    Nat.mod_mul_mod _ _ _
  have hbit : (G0 g * n).testBit (j * 3706 + 340 + i) = (R * X).testBit (j * 3706 + 340 + i) := by
    rw [hG]
    have e1 := Nat.testBit_mod_two_pow ((R % 2 ^ (2703 * 3706)) * X) (2703 * 3706)
      (j * 3706 + 340 + i)
    have e2 := Nat.testBit_mod_two_pow (R * X) (2703 * 3706) (j * 3706 + 340 + i)
    rw [hmod] at e1
    simp only [hz, decide_true, Bool.true_and] at e1 e2
    rw [← e1, e2]
  rw [hbit]
  have hrl := rj_lt (e := g.e) (s := g.s) (j := j) hp
  have hpos : j * 3706 + 340 + i = j * 3706 + rj g.p g.e g.s j + (340 + i - rj g.p g.e g.s j) := by
    omega
  rw [hpos, hR.1 j _ (by omega) (by omega), hc.1 _ (by omega), phase_mod hp hp341]

/-! ### Valid mask -/

theorem growV_spec : ∀ n F R, (∀ j i, j < R → i < 2703 → F.testBit (j * 3706 + 340 + i) = true) →
    ∀ j i, j < R * 2 ^ n → i < 2703 → (growV F R n).testBit (j * 3706 + 340 + i) = true := by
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
      have h1 : (j'' + R) * 3706 + 340 + i' ≥ R * 3706 := by nlinarith
      have h2 : (j'' + R) * 3706 + 340 + i' - R * 3706 = j'' * 3706 + 340 + i' := by
        rw [Nat.add_mul]; omega
      simp only [h1, decide_true, Bool.true_and, h2]
      exact h j'' i' (by omega) hi'

theorem valid_bit {i j : Nat} (hi : i < 2703) (hj : j < 2703) :
    valid.testBit (j * 3706 + 340 + i) = true := by
  unfold valid
  apply growV_spec 12 _ 1 _ j i (by norm_num; omega) hi
  intro j' i' hj' hi'
  have : j' = 0 := by omega
  subst this
  rw [Nat.testBit_shiftLeft]
  simp only [Nat.zero_mul, Nat.zero_add, ge_iff_le, Nat.le_add_right, decide_true,
    Bool.true_and, Nat.add_sub_cancel_left, Nat.testBit_two_pow_sub_one, hi', decide_true]

/-! ### Soundness of one gate for an actual solution -/

theorem b_box {b : GaussianInt} (hb : b.norm.natAbs ≤ 1825676) :
    -1351 ≤ b.re ∧ b.re ≤ 1351 ∧ -1351 ≤ b.im ∧ b.im ≤ 1351 := by
  have hn : b.norm = b.re * b.re + b.im * b.im := by
    rw [Zsqrtd.norm_def]; ring
  have h0 : 0 ≤ b.norm := by rw [hn]; nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  have h1 : b.norm ≤ 1825676 := by
    have h2 := Int.natAbs_of_nonneg h0
    rw [← h2]; exact_mod_cast hb
  rw [hn] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg b.re, sq_nonneg b.im]

theorem mask_bit {g : Gate} (hg : GateOK g = true) (ht : TabGood g.p g.tab)
    {a b c : GaussianInt} {x y : Nat} (hx : c.re = x) (hy : c.im = y)
    (he : a ^ 3 + b ^ 5 = c ^ 7) (hr : -1351 ≤ b.re) (hi : -1351 ≤ b.im) :
    (mask g x y).testBit (((b.re + 1351).toNat + g.e * (b.im + 1351).toNat + g.s) % g.p) = true := by
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he'⟩, hs⟩, _⟩, _⟩, _⟩, _⟩ := hg
  have h1 := G33.reduce_pow hp he' he
  have h2 := G33.res_sub hp h1
  have h3 : (G33.cubeList g.p g.p).testBit (G33.val g.p g.e a ^ 3 % g.p) = true :=
    G33.cubeBit (G33.val_lt hp _ _)
  rw [← h2] at h3
  have hC : G33.val g.p g.e c ^ 7 % g.p < g.p := Nat.mod_lt _ hp
  have hB : G33.val g.p g.e b < g.p := G33.val_lt hp _ _
  have h4 := ht _ _ hC hB h3
  have hvc : G33.val g.p g.e c = (x + g.e * y) % g.p := G33.val_natCast hp hx hy
  have hvb := G33.val_shift_by (p := g.p) (e := g.e) (k := 1351) hp (b := b)
    (by push_cast; omega) (by push_cast; omega)
  push_cast at hvb
  rw [hvc, hvb, ← hs] at h4
  unfold mask
  exact h4

/-! ### The whole sieve -/

def GatesOK (gs : List Gate) : Prop := ∀ g ∈ gs, GateOK g = true ∧ TabGood g.p g.tab

theorem gok_cons {g : Gate} {gs : List Gate} (h1 : GateOK g = true) (h2 : TabGood g.p g.tab)
    (h3 : GatesOK gs) : GatesOK (g :: gs) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with h | h
  · subst h; exact ⟨h1, h2⟩
  · exact h3 g' h

theorem gok_nil : GatesOK [] := by
  intro g hg; cases hg

theorem sieve_bit {gs : List Gate} (hgs : GatesOK gs) {a b c : GaussianInt} {x y : Nat}
    (hx : c.re = x) (hy : c.im = y) (he : a ^ 3 + b ^ 5 = c ^ 7)
    (hr : -1351 ≤ b.re) (hr' : b.re ≤ 1351) (hi : -1351 ≤ b.im) (hi' : b.im ≤ 1351) (n : Nat) :
    (sieveN x y gs n).testBit ((b.im + 1351).toNat * 3706 + 340 + (b.re + 1351).toNat) = true := by
  induction gs generalizing n with
  | nil => simp only [sieveN]; exact valid_bit (by omega) (by omega)
  | cons g gs ih =>
    cases n with
    | zero => simp only [sieveN]; exact valid_bit (by omega) (by omega)
    | succ n =>
      simp only [sieveN, Nat.testBit_and, Bool.and_eq_true]
      have hg := hgs g (List.mem_cons.mpr (Or.inl rfl))
      refine ⟨?_, ih (fun g' hg' => hgs g' (List.mem_cons.mpr (Or.inr hg'))) n⟩
      have hmn : mask g x y < 2 ^ g.p := by unfold mask; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [gate_bit hg.1 hmn (by omega) (by omega)]
      exact mask_bit hg.1 hg.2 hx hy he hr hi

def Good (x y : Nat) : Prop :=
  ∀ a b c : GaussianInt, c.re = x → c.im = y → 2 ≤ c.norm.natAbs → IsCoprime b c →
    b.norm.natAbs ≤ 1825676 → a ^ 3 + b ^ 5 ≠ c ^ 7

theorem good_of_zero {gs : List Gate} (hgs : GatesOK gs) {x y n : Nat}
    (h : sieveN x y gs n = 0) : Good x y := by
  intro a b c hx hy _ _ hb he
  obtain ⟨hr, hr', hi, hi'⟩ := b_box hb
  have := sieve_bit hgs hx hy he hr hr' hi hi' n
  rw [h, Nat.zero_testBit] at this
  exact absurd this (by decide)

def flagsOf : List (Nat × Nat × Int × Int) → Nat
  | [] => 0
  | t :: ts => flagsOf ts ||| (1 <<< (t.2.1 * 3706 + 340 + t.1))

def multOK (x y : Nat) (t : Nat × Nat × Int × Int) : Bool :=
  decide (t.1 < 2703) && decide ((t.1 : Int) - 1351 = (x : Int) * t.2.2.1 - (y : Int) * t.2.2.2) &&
    decide ((t.2.1 : Int) - 1351 = (x : Int) * t.2.2.2 + (y : Int) * t.2.2.1)

theorem flags_mem : ∀ (L : List (Nat × Nat × Int × Int)) (q : Nat),
    (flagsOf L).testBit q = true → ∃ t ∈ L, q = t.2.1 * 3706 + 340 + t.1 := by
  intro L
  induction L with
  | nil => intro q h; simp [flagsOf] at h
  | cons t ts ih =>
    intro q h
    simp only [flagsOf, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨t', ht', hq⟩ := ih q h
      exact ⟨t', List.mem_cons.mpr (Or.inr ht'), hq⟩
    · exact ⟨t, List.mem_cons.mpr (Or.inl rfl), h.symm⟩

theorem good_of_flags {gs : List Gate} (hgs : GatesOK gs) {x y n : Nat}
    (L : List (Nat × Nat × Int × Int))
    (h : sieveN x y gs n = flagsOf L) (hL : L.all (multOK x y) = true) : Good x y := by
  intro a b c hx hy hlo hcop hb he
  obtain ⟨hr, hr', hi, hi'⟩ := b_box hb
  have hbit := sieve_bit hgs hx hy he hr hr' hi hi' n
  rw [h] at hbit
  obtain ⟨t, htL, hq⟩ := flags_mem L _ hbit
  have ht := List.all_eq_true.mp hL t htL
  simp only [multOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
  have hi1 : (b.re + 1351).toNat = t.1 := by omega
  have hj1 : (b.im + 1351).toNat = t.2.1 := by omega
  have hbr : b.re = (t.1 : Int) - 1351 := by omega
  have hbi : b.im = (t.2.1 : Int) - 1351 := by omega
  apply G33.block hcop hlo t.2.2.1 t.2.2.2
  · rw [hx, hy, hbr]; linarith
  · rw [hx, hy, hbi]; linarith

theorem good_lo {x y : Nat} (h : x * x + y * y < 2) : Good x y := by
  intro a b c hx hy hlo
  exfalso
  have hn : c.norm = c.re * c.re + c.im * c.im := by rw [Zsqrtd.norm_def]; ring
  rw [hx, hy] at hn
  have h2 : c.norm = ((x * x + y * y : Nat) : Int) := by rw [hn]; push_cast; ring
  have h0 : 0 ≤ c.norm := by rw [h2]; positivity
  have h3 : ((c.norm.natAbs : Nat) : Int) = ((x * x + y * y : Nat) : Int) := by
    rw [Int.natAbs_of_nonneg h0, h2]
  have h4 : c.norm.natAbs = x * x + y * y := by exact_mod_cast h3
  omega

/-! ### Ranges of consecutive sector points -/

def chkR (gs : List Gate) (x : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | y, n :: ns => (sieveN x y gs n == 0) && chkR gs x (y + 1) ns

theorem chkR_good {gs : List Gate} (hgs : GatesOK gs) {x : Nat} :
    ∀ (ns : List Nat) (y0 : Nat), chkR gs x y0 ns = true →
      ∀ y, y0 ≤ y → y < y0 + ns.length → Good x y := by
  intro ns
  induction ns with
  | nil => intro y0 _ y h1 h2; simp only [List.length_nil, Nat.add_zero] at h2; omega
  | cons n ns ih =>
    intro y0 h y h1 h2
    simp only [chkR, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h0, hr⟩ := h
    by_cases hy : y = y0
    · subst hy; exact good_of_zero hgs h0
    · simp only [List.length_cons] at h2
      exact ih (y0 + 1) hr y (by omega) (by omega)

theorem chkR_good' {gs : List Gate} (hgs : GatesOK gs) {x y0 L : Nat} {ns : List Nat}
    (h : chkR gs x y0 ns = true) (hL : ns.length = L) :
    ∀ y, y0 ≤ y → y < y0 + L → Good x y := by
  subst hL; exact chkR_good hgs ns y0 h

def RowGood (x : Nat) : Prop := ∀ y, y ≤ x → x * x + y * y ≤ 524287 → Good x y

theorem fa {P : Nat → Prop} {l1 l2 : List Nat} (h1 : ∀ t ∈ l1, P t)
    (h2 : ∀ t ∈ l2, P t) : ∀ t ∈ l1 ++ l2, P t := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

theorem fa0 {P : Nat → Prop} : ∀ t ∈ ([] : List Nat), P t := by
  intro t ht; cases ht

theorem fc {P : Nat → Prop} {a : Nat} {l : List Nat} (h1 : P a) (h2 : ∀ t ∈ l, P t) :
    ∀ t ∈ a :: l, P t := by
  intro t ht
  rcases List.mem_cons.mp ht with h | h
  · subst h; exact h1
  · exact h2 t h

theorem cbox {c : GaussianInt} (hlo : 2 ≤ c.norm.natAbs) (hhi : c.norm.natAbs ≤ 524287)
    (hs : 0 ≤ c.im ∧ c.im ≤ c.re) :
    ∃ x y : ℕ, x ≤ 724 ∧ y ≤ x ∧ x * x + y * y ≤ 524287 ∧
      c.re = (x : ℤ) ∧ c.im = (y : ℤ) := by
  obtain ⟨h0, h1⟩ := hs
  have hre : 0 ≤ c.re := le_trans h0 h1
  have hn : c.norm = c.re * c.re + c.im * c.im := by
    rw [Zsqrtd.norm_def]; ring
  have hN : ((c.norm.natAbs : ℕ) : ℤ) = c.re * c.re + c.im * c.im := by
    rw [Int.natAbs_of_nonneg (by rw [hn]; positivity)]; exact hn
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le hre
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hx, hy] at hN
  have hN' : c.norm.natAbs = x * x + y * y := by exact_mod_cast hN
  refine ⟨x, y, ?_, ?_, ?_, hx, hy⟩
  · nlinarith
  · rw [hx, hy] at h1; exact_mod_cast h1
  · omega

end QSI
