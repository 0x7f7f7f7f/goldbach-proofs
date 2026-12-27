import Conjectures.GaussianBeal.QuinticSevenInner.Base

namespace GCL
open QSI (Gate G0 GateOK valid valid_bit b_box flagsOf flags_mem multOK gate_bit)

def mask (r : Nat) (g : Gate) (x y : Nat) : Nat :=
  (g.tab >>> ((((x + g.e * y) % g.p) ^ r % g.p) * g.p)) % 2 ^ g.p

def sieveN (r : Nat) (x y : Nat) : List Gate → Nat → Nat
  | [], _ => valid
  | _ :: _, 0 => valid
  | g :: gs, n + 1 => (G0 g * mask r g x y) &&& sieveN r x y gs n

def TabGood (p tab : Nat) : Prop :=
  ∀ C v, C < p → v < p → (G33.cubeList p p).testBit ((C + p - v ^ 7 % p) % p) = true →
    ((tab >>> (C * p)) % 2 ^ p).testBit v = true

def tabB (p tab : Nat) : Bool :=
  G33.spanB (fun C => G33.spanB (fun v =>
    !(G33.cubeList p p).testBit ((C + p - v ^ 7 % p) % p) ||
      ((tab >>> (C * p)) % 2 ^ p).testBit v) 0 p) 0 p

theorem tabGood_of {p tab : Nat} (h : tabB p tab = true) : TabGood p tab := by
  intro C v hC hv hc
  have h1 := G33.readSpan h (Nat.zero_le C) (by omega)
  have h2 := G33.readSpan h1 (Nat.zero_le v) (by omega)
  simp only [hc, Bool.not_true, Bool.false_or] at h2
  exact h2

theorem mask_bit {r : Nat} {g : Gate} (hg : GateOK g = true) (ht : TabGood g.p g.tab)
    {a b c : GaussianInt} {x y : Nat} (hx : c.re = x) (hy : c.im = y)
    (he : a ^ 3 + b ^ 7 = c ^ r) (hr : -1351 ≤ b.re) (hi : -1351 ≤ b.im) :
    (mask r g x y).testBit (((b.re + 1351).toNat + g.e * (b.im + 1351).toNat + g.s) % g.p) = true := by
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he'⟩, hs⟩, _⟩, _⟩, _⟩, _⟩ := hg
  have h1 := G33.reduce_pow hp he' he
  have h2 := G33.res_sub hp h1
  have h3 : (G33.cubeList g.p g.p).testBit (G33.val g.p g.e a ^ 3 % g.p) = true :=
    G33.cubeBit (G33.val_lt hp _ _)
  rw [← h2] at h3
  have hC : G33.val g.p g.e c ^ r % g.p < g.p := Nat.mod_lt _ hp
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

theorem sieve_bit {r : Nat} {gs : List Gate} (hgs : GatesOK gs) {a b c : GaussianInt} {x y : Nat}
    (hx : c.re = x) (hy : c.im = y) (he : a ^ 3 + b ^ 7 = c ^ r)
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
      have hmn : mask r g x y < 2 ^ g.p := by unfold mask; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [gate_bit hg.1 hmn (by omega) (by omega)]
      exact mask_bit hg.1 hg.2 hx hy he hr hi

def Good (r x y : Nat) : Prop :=
  ∀ a b c : GaussianInt, c.re = x → c.im = y → 2 ≤ c.norm.natAbs → IsCoprime b c →
    b.norm.natAbs ≤ 1825676 → a ^ 3 + b ^ 7 ≠ c ^ r

theorem good_of_zero {r : Nat} {gs : List Gate} (hgs : GatesOK gs) {x y n : Nat}
    (h : sieveN r x y gs n = 0) : Good r x y := by
  intro a b c hx hy _ _ hb he
  obtain ⟨hr, hr', hi, hi'⟩ := b_box hb
  have := sieve_bit (r := r) hgs hx hy he hr hr' hi hi' n
  rw [h, Nat.zero_testBit] at this
  exact absurd this (by decide)

theorem good_of_flags {r : Nat} {gs : List Gate} (hgs : GatesOK gs) {x y n : Nat}
    (L : List (Nat × Nat × Int × Int))
    (h : sieveN r x y gs n = flagsOf L) (hL : L.all (multOK x y) = true) : Good r x y := by
  intro a b c hx hy hlo hcop hb he
  obtain ⟨hr, hr', hi, hi'⟩ := b_box hb
  have hbit := sieve_bit (r := r) hgs hx hy he hr hr' hi hi' n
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

def chkR (r : Nat) (gs : List Gate) (x : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | y, n :: ns => (sieveN r x y gs n == 0) && chkR r gs x (y + 1) ns

theorem chkR_good {r : Nat} {gs : List Gate} (hgs : GatesOK gs) {x : Nat} :
    ∀ (ns : List Nat) (y0 : Nat), chkR r gs x y0 ns = true →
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

theorem chkR_good' {r : Nat} {gs : List Gate} (hgs : GatesOK gs) {x y0 L : Nat} {ns : List Nat}
    (h : chkR r gs x y0 ns = true) (hL : ns.length = L) :
    ∀ y, y0 ≤ y → y < y0 + L → Good r x y := by
  subst hL; exact chkR_good hgs ns y0 h


end GCL
