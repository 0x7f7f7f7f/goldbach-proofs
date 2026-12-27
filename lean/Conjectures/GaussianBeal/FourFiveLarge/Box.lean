import Conjectures.GaussianBeal.QuinticSevenInner.Base

/-! Adapt the certified full-box residue masks of QuinticSevenInner.Base
to the fourth powers, variable r, and both signs of both coordinates of c. -/
namespace G45Large.Box

open QSI (Gate G0 valid valid_bit GateOK gate_bit b_box)
def fourthList (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => fourthList p k ||| (1 <<< (k^4 % p))

theorem fourthBit {i p n : Nat} (hi : i < n) :
    (fourthList p n).testBit (i^4 % p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fourthList,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i = n
    · right
      rw [h,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      simp
    · exact Or.inl (ih (by omega))

def mask (g : Gate) (r x y : Nat) : Nat :=
  (g.tab >>> ((((x + g.e * y + (g.p - ((1 + g.e) * 163) % g.p)) % g.p) ^ r % g.p) * g.p)) % 2 ^ g.p

def sieveN (r x y : Nat) : List Gate → Nat → Nat
  | [], _ => valid
  | _ :: _, 0 => valid
  | g :: gs, n + 1 => (G0 g * mask g r x y) &&& sieveN r x y gs n

def TabGood (p tab : Nat) : Prop :=
  ∀ C v, C < p → v < p → (fourthList p p).testBit ((C + p - v ^ 5 % p) % p) = true →
    ((tab >>> (C * p)) % 2 ^ p).testBit v = true

def tabB (p tab : Nat) : Bool :=
  G33.spanB (fun C => G33.spanB (fun v =>
    !(fourthList p p).testBit ((C + p - v ^ 5 % p) % p) ||
      ((tab >>> (C * p)) % 2 ^ p).testBit v) 0 p) 0 p

theorem tabGood_of {p tab : Nat} (h : tabB p tab = true) : TabGood p tab := by
  intro C v hC hv hc
  have h1 := G33.readSpan h (Nat.zero_le C) (by omega)
  have h2 := G33.readSpan h1 (Nat.zero_le v) (by omega)
  simp only [hc, Bool.not_true, Bool.false_or] at h2
  exact h2

theorem mask_bit {g : Gate} (hg : GateOK g = true) (ht : TabGood g.p g.tab)
    {a b c : GaussianInt} {r x y : Nat} (hx : c.re = (x : ℤ) - 163) (hy : c.im = (y : ℤ) - 163)
    (he : a ^ 4 + b ^ 5 = c ^ r) (hr : -1351 ≤ b.re) (hi : -1351 ≤ b.im) :
    (mask g r x y).testBit (((b.re + 1351).toNat + g.e * (b.im + 1351).toNat + g.s) % g.p) = true := by
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he'⟩, hs⟩, _⟩, _⟩, _⟩, _⟩ := hg
  have h1 := G33.reduce_pow hp he' he
  have h2 := G33.res_sub hp h1
  have h3 : (fourthList g.p g.p).testBit (G33.val g.p g.e a ^ 4 % g.p) = true :=
    fourthBit (G33.val_lt hp _ _)
  rw [← h2] at h3
  have hC : G33.val g.p g.e c ^ r % g.p < g.p := Nat.mod_lt _ hp
  have hB : G33.val g.p g.e b < g.p := G33.val_lt hp _ _
  have h4 := ht _ _ hC hB h3
  have hvc := G33.val_shift_by (p := g.p) (e := g.e) (k := 163) hp (b := c)
    (by push_cast; omega) (by push_cast; omega)
  push_cast at hvc
  rw [show (c.re + 163).toNat = x by omega,show (c.im + 163).toNat = y by omega] at hvc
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

theorem sieve_bit {gs : List Gate} (hgs : GatesOK gs) {a b c : GaussianInt} {r x y : Nat}
    (hx : c.re = (x : ℤ) - 163) (hy : c.im = (y : ℤ) - 163) (he : a ^ 4 + b ^ 5 = c ^ r)
    (hr : -1351 ≤ b.re) (hr' : b.re ≤ 1351) (hi : -1351 ≤ b.im) (hi' : b.im ≤ 1351) (n : Nat) :
    (sieveN r x y gs n).testBit ((b.im + 1351).toNat * 3706 + 340 + (b.re + 1351).toNat) = true := by
  induction gs generalizing n with
  | nil => simp only [sieveN]; exact valid_bit (by omega) (by omega)
  | cons g gs ih =>
    cases n with
    | zero => simp only [sieveN]; exact valid_bit (by omega) (by omega)
    | succ n =>
      simp only [sieveN, Nat.testBit_and, Bool.and_eq_true]
      have hg := hgs g (List.mem_cons.mpr (Or.inl rfl))
      refine ⟨?_, ih (fun g' hg' => hgs g' (List.mem_cons.mpr (Or.inr hg'))) n⟩
      have hmn : mask g r x y < 2 ^ g.p := by unfold mask; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [gate_bit hg.1 hmn (by omega) (by omega)]
      exact mask_bit hg.1 hg.2 hx hy he hr hi

def Good (r x y : Nat) : Prop :=
  ∀ a b c : GaussianInt, c.re = (x : ℤ) - 163 → c.im = (y : ℤ) - 163 → 2 ≤ c.norm.natAbs → IsCoprime b c →
    b.norm.natAbs ≤ 1825676 → a ^ 4 + b ^ 5 ≠ c ^ r

theorem good_of_zero {gs : List Gate} (hgs : GatesOK gs) {r x y n : Nat}
    (h : sieveN r x y gs n = 0) : Good r x y := by
  intro a b c hx hy _ _ hb he
  obtain ⟨hr, hr', hi, hi'⟩ := b_box hb
  have := sieve_bit hgs hx hy he hr hr' hi hi' n
  rw [h, Nat.zero_testBit] at this
  exact absurd this (by decide)


structure Witness where
  j : Nat
  k : Nat
  d : Int
  e : Int
  u : Int
  v : Int
  w : Int
  z : Int

def flagsOf : List Witness → Nat
  | [] => 0
  | t :: ts => flagsOf ts ||| (1 <<< (t.k * 3706 + 340 + t.j))

def multOK (x y : Nat) (t : Witness) : Bool :=
  decide (t.j < 2703) && decide (2 ≤ t.d*t.d + t.e*t.e) &&
  decide ((t.j : Int) - 1351 = t.d*t.u - t.e*t.v) &&
  decide ((t.k : Int) - 1351 = t.d*t.v + t.e*t.u) &&
  decide ((x : Int) - 163 = t.d*t.w - t.e*t.z) &&
  decide ((y : Int) - 163 = t.d*t.z + t.e*t.w)

theorem flags_mem : ∀ (L : List (Witness)) (q : Nat),
    (flagsOf L).testBit q = true → ∃ t ∈ L, q = t.k * 3706 + 340 + t.j := by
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

theorem good_of_flags {gs : List Gate} (hgs : GatesOK gs) {r x y n : Nat}
    (L : List (Witness))
    (h : sieveN r x y gs n = flagsOf L) (hL : L.all (multOK x y) = true) : Good r x y := by
  intro a b c hx hy hlo hcop hb he
  obtain ⟨hr, hr', hi, hi'⟩ := b_box hb
  have hbit := sieve_bit hgs hx hy he hr hr' hi hi' n
  rw [h] at hbit
  obtain ⟨t, htL, hq⟩ := flags_mem L _ hbit
  have ht := List.all_eq_true.mp hL t htL
  simp only [multOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨ht1, hn⟩, hu⟩, hv⟩, hw⟩, hz⟩ := ht
  have hi1 : (b.re + 1351).toNat = t.j := by omega
  have hj1 : (b.im + 1351).toNat = t.k := by omega
  let d : GaussianInt := ⟨t.d, t.e⟩
  have hd : d ∣ c := by
    refine ⟨(⟨t.w,t.z⟩ : GaussianInt), ?_⟩
    apply Zsqrtd.ext
    · change c.re = t.d * t.w + (-1 : ℤ) * t.e * t.z
      rw [hx, hw]; ring
    · exact hy.trans hz
  have hd2 : 2 ≤ d.norm.natAbs := by
    have eq : d.norm = t.d*t.d + t.e*t.e := by
      unfold d; rw [Zsqrtd.norm_def]; dsimp; ring
    rw [eq]; omega
  apply G33.block (hcop.of_isCoprime_of_dvd_right hd) hd2 t.u t.v
  · change b.re = t.d*t.u - t.e*t.v
    omega
  · change b.im = t.d*t.v + t.e*t.u
    omega

def size (x y : Nat) : ℤ := ((x:ℤ)-163)^2 + ((y:ℤ)-163)^2

theorem csize {c : GaussianInt} {x y : Nat} (hx : c.re = (x : ℤ) - 163)
    (hy : c.im = (y : ℤ) - 163) : (c.norm.natAbs : ℤ) = size x y := by
  have hn : c.norm = size x y := by rw [Zsqrtd.norm_def,hx,hy]; unfold size; ring
  rw [Int.natAbs_of_nonneg (by rw [hn]; unfold size; positivity), hn]

theorem good_lo {r x y : Nat} (h : size x y < 2) : Good r x y := by
  intro a b c hx hy hlo
  have := csize hx hy
  omega

def chkR (gs : List Gate) (r x : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | y, n :: ns => (sieveN r x y gs n == 0) && chkR gs r x (y + 1) ns

theorem chkR_good {gs : List Gate} (hgs : GatesOK gs) {r x : Nat} :
    ∀ (ns : List Nat) (y0 : Nat), chkR gs r x y0 ns = true →
      ∀ y, y0 ≤ y → y < y0 + ns.length → Good r x y := by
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

theorem chkR_good' {gs : List Gate} (hgs : GatesOK gs) {r x y0 L : Nat} {ns : List Nat}
    (h : chkR gs r x y0 ns = true) (hL : ns.length = L) :
    ∀ y, y0 ≤ y → y < y0 + L → Good r x y := by
  subst hL; exact chkR_good hgs ns y0 h


def RowGood (t : Nat × Nat × Nat) : Prop :=
  ∀ y : Nat, size t.2.2 y ≤ (t.2.1:ℤ) → Good t.1 t.2.2 y

theorem row_of {r M x u : Nat} (hu : u ≤ 163)
    (lim : (M:ℤ) < ((x:ℤ)-163)^2 + ((u:ℤ)+1)^2)
    (h : ∀ y : Nat, 163-u ≤ y → y ≤ 163+u → Good r x y) :
    RowGood (r,M,x) := by
  intro y hy
  change ((x:ℤ)-163)^2 + ((y:ℤ)-163)^2 ≤ (M:ℤ) at hy
  apply h
  · by_contra bad
    have h1 : (y:ℤ)-163 ≤ -((u:ℤ)+1) := by omega
    nlinarith [mul_nonneg (by linarith : 0 ≤ -((u:ℤ)+1)-((y:ℤ)-163))
      (by linarith : 0 ≤ ((u:ℤ)+1)-((y:ℤ)-163))]
  · by_contra bad
    have h1 : (u:ℤ)+1 ≤ (y:ℤ)-163 := by omega
    nlinarith [mul_nonneg (by linarith : 0 ≤ (y:ℤ)-163-((u:ℤ)+1))
      (by linarith : 0 ≤ ((u:ℤ)+1)+((y:ℤ)-163))]

theorem combineRows {P : (Nat × Nat × Nat) → Prop} {l1 l2 : List (Nat × Nat × Nat)} (h1 : ∀ t ∈ l1, P t)
    (h2 : ∀ t ∈ l2, P t) : ∀ t ∈ l1 ++ l2, P t := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

theorem combineRows0 {P : (Nat × Nat × Nat) → Prop} : ∀ t ∈ ([] : List (Nat × Nat × Nat)), P t := by
  intro t ht; cases ht

theorem consRow {P : (Nat × Nat × Nat) → Prop} {a : (Nat × Nat × Nat)} {l : List (Nat × Nat × Nat)} (h1 : P a) (h2 : ∀ t ∈ l, P t) :
    ∀ t ∈ a :: l, P t := by
  intro t ht
  rcases List.mem_cons.mp ht with h | h
  · subst h; exact h1
  · exact h2 t h

end G45Large.Box
