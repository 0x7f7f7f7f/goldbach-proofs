import Conjectures.Collatz.FourthCutProfile.CutProfileLongRange


/-! Section C per-label bounds (guide part C), n ≥ M k. Built after the other rb4 pieces. -/

namespace CutProfileSharp
open FourthLift Finset
open scoped Classical

/-- the InverseSublinearBias two-sided bound, as a hypothesis -/
def Isb (M0 : ℕ) (C0 : ℝ) : Prop := ∀ n k z : ℕ, M0 * k ≤ n → z % 3 ≠ 0 →
    |((wt k * size (fun _ => True) k n z : ℕ) : ℝ) - (n.choose k : ℝ)|
      ≤ C0 * ((k : ℝ) / n) * (n.choose k : ℝ)

theorem isb_holds : ∃ M0 : ℕ, ∃ C0 : ℝ, 1 ≤ M0 ∧ 3 ≤ C0 ∧ Isb M0 C0 := by
  obtain ⟨M, C, h1, h2, h3⟩ := CutProfileSublinear.isb_all
  exact ⟨M, C, h1, h2, h3⟩

noncomputable def fr (m d : ℕ) : ℝ := (m.choose d : ℝ) / (wt d : ℝ)

theorem wt_pos (d : ℕ) : (0 : ℝ) < (wt d : ℝ) := by
  unfold wt q; split_ifs <;> positivity

theorem fr_nonneg (m d : ℕ) : 0 ≤ fr m d := by
  unfold fr; have := wt_pos d; positivity

theorem fr_pos {m d : ℕ} (h : d ≤ m) : 0 < fr m d := by
  unfold fr
  have := wt_pos d
  have : (0 : ℝ) < (m.choose d : ℝ) := by exact_mod_cast Nat.choose_pos h
  positivity

theorem rel_small {C0 : ℝ} (hC0 : 0 ≤ C0) {m d : ℕ} (h2 : 2 * C0 * d ≤ m) :
    C0 * ((d : ℝ) / m) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · have hm : (0 : ℝ) < m := by exact_mod_cast h0
    rw [mul_div_assoc', div_le_iff₀ hm]; linarith

theorem fib_upper {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {m d z : ℕ}
    (h1 : M0 * d ≤ m) (h2 : 2 * C0 * d ≤ m) (hz : z % 3 ≠ 0) :
    (size (fun _ => True) d m z : ℝ) ≤ 3 / 2 * fr m d := by
  have hb := h m d z h1 hz
  have hs := rel_small hC0 h2
  have hc : (0 : ℝ) ≤ (m.choose d : ℝ) := by positivity
  have hw := wt_pos d
  rw [abs_le] at hb
  push_cast at hb
  have : (wt d : ℝ) * size (fun _ => True) d m z ≤ 3 / 2 * (m.choose d : ℝ) := by nlinarith
  unfold fr
  rw [mul_div_assoc', le_div_iff₀ hw]; linarith

theorem fib_lower {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {m d z : ℕ}
    (h1 : M0 * d ≤ m) (h2 : 2 * C0 * d ≤ m) (hz : z % 3 ≠ 0) :
    1 / 2 * fr m d ≤ (size (fun _ => True) d m z : ℝ) := by
  have hb := h m d z h1 hz
  have hs := rel_small hC0 h2
  have hc : (0 : ℝ) ≤ (m.choose d : ℝ) := by positivity
  have hw := wt_pos d
  rw [abs_le] at hb
  push_cast at hb
  have : 1 / 2 * (m.choose d : ℝ) ≤ (wt d : ℝ) * size (fun _ => True) d m z := by nlinarith
  unfold fr
  rw [mul_div_assoc', div_le_iff₀ hw]; linarith

/-- wt (a + r + b) ≤ (3/2) 3^r wt a wt b for a ≥ 1 -/
theorem wt_split (a r b : ℕ) (ha : 1 ≤ a) :
    (wt (a + r + b) : ℝ) ≤ 3 / 2 * 3 ^ r * wt a * wt b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  unfold wt q
  rw [if_neg (by omega), if_neg (by omega)]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp only [add_zero, if_true]
    rw [show a' + 1 + r - 1 = a' + r by omega, show a' + 1 - 1 = a' by omega]
    push_cast
    rw [pow_add]
    have : (0 : ℝ) ≤ 3 ^ a' * 3 ^ r := by positivity
    nlinarith
  · rw [if_neg (by omega)]
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [show a' + 1 + r + (b' + 1) - 1 = a' + r + b' + 1 by omega, show a' + 1 - 1 = a' by omega,
      show b' + 1 - 1 = b' by omega]
    push_cast
    rw [pow_succ, pow_add, pow_add]
    have : (0 : ℝ) ≤ 3 ^ a' * 3 ^ r * 3 ^ b' := by positivity
    nlinarith

/-- wt (i + j) 3^i ≤ q(i+1) wt i wt j for i, j ≥ 1 -/
theorem wt_q (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (wt (i + j) : ℝ) * 3 ^ i ≤ (q (i + 1) : ℝ) * wt i * wt j := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  unfold wt q
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [show i' + 1 + (j' + 1) - 1 = i' + j' + 1 by omega, show i' + 1 + 1 - 1 = i' + 1 by omega,
    show i' + 1 - 1 = i' by omega, show j' + 1 - 1 = j' by omega]
  push_cast
  rw [pow_succ, pow_add, pow_succ]
  have : (0 : ℝ) ≤ 3 ^ i' * 3 ^ j' * 3 ^ i' := by positivity
  nlinarith

/-- range facts used throughout -/
structure Range (M0 : ℕ) (C0 : ℝ) (n k : ℕ) : Prop where
  hM : (M0 + 2) * k ≤ n
  hC : 2 * C0 * k + k ≤ n

theorem Range.sub {M0 : ℕ} {C0 : ℝ} (hC0 : 0 ≤ C0) {n k : ℕ} (hr : Range M0 C0 n k) {a d : ℕ}
    (ha : a ≤ k) (hd : d ≤ k) : M0 * d ≤ n - a ∧ 2 * C0 * d ≤ ((n - a : ℕ) : ℝ) := by
  have h1 := hr.hM
  have h2 := hr.hC
  constructor
  · have : M0 * d ≤ M0 * k := Nat.mul_le_mul_left _ hd
    have : (M0 + 2) * k = M0 * k + 2 * k := by ring
    omega
  · rw [Nat.cast_sub (by nlinarith)]
    have : (d : ℝ) ≤ k := by exact_mod_cast hd
    have : (a : ℝ) ≤ k := by exact_mod_cast ha
    nlinarith

theorem Range.add {M0 : ℕ} {C0 : ℝ} (hC0 : 0 ≤ C0) {n k : ℕ} (hr : Range M0 C0 n k) (a : ℕ) {d : ℕ}
    (hd : d ≤ k) : M0 * d ≤ n + a ∧ 2 * C0 * d ≤ ((n + a : ℕ) : ℝ) := by
  have := Range.sub hC0 hr (a := 0) (Nat.zero_le _) hd
  simp only [Nat.sub_zero] at this
  refine ⟨by omega, ?_⟩
  push_cast; have : (0 : ℝ) ≤ a := by positivity
  linarith

/-- subjects are at least half the main term -/
theorem subjects_lower {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {n k y : ℕ}
    (hr : Range M0 C0 n k) (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    1 / 2 * fr (2 * n) k ≤ ((subjects n y).card : ℝ) := by
  have hb := bandEq n k y hlo hup
  have := Range.add hC0 hr n (le_refl k)
  rw [show n + n = 2 * n by ring] at this
  have hl := fib_lower h hC0 this.1 this.2 hy
  rw [hb]; exact hl

/-- one shifted layer d > i -/
theorem layer_bound {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {n k y i u d : ℕ}
    (hr : Range M0 C0 n k) (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0)
    (hi : 1 ≤ i) (hid : i < d) (hdk : d ≤ k) :
    (((CutProfileTagged.entrySet n y i u).filter (fun x => K (n + i) x = d)).card : ℝ)
      ≤ 27 / 4 * fr n i * fr (n - i) (k - d) := by
  have hkn : k ≤ n := by have := hr.hM; nlinarith
  have hfd : 0 < fr (n + i) d := fr_pos (by omega)
  have hfi := fr_nonneg n i
  set C := 3 * fr n i / fr (n + i) d with hCdef
  have hC : 0 ≤ C := by positivity
  have h2 : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) i
  have hlay := CutProfileTagged.tagged_layer (n := n) (k := k) (i := i) (l := i) (y := y) (u := u)
    (d := d) (by omega) (by omega) h2 hlo hup C hC (by
      intro w z hw _ _ hz
      have ri := Range.sub hC0 hr (a := 0) (Nat.zero_le _) (d := i) (by omega)
      simp only [Nat.sub_zero] at ri
      have hu := fib_upper h hC0 ri.1 ri.2 hw
      have rd := Range.add hC0 hr i hdk
      have hl := fib_lower h hC0 rd.1 rd.2 hz
      calc (size (fun _ => True) i n w : ℝ) ≤ 3 / 2 * fr n i := hu
        _ = C * (1 / 2 * fr (n + i) d) := by rw [hCdef]; field_simp
        _ ≤ C * size (fun _ => True) d (n + i) z := mul_le_mul_of_nonneg_left hl hC)
  have hrow := CutProfileRows.cut_row (n := n) (k := k) (y := y) (m := n + i) (d := d) (by omega)
    (by omega) hlo hup (3 / 2 * fr (n + i) d) (by positivity) (by
      intro v hv
      have rd := Range.add hC0 hr i hdk
      exact fib_upper h hC0 rd.1 rd.2 hv)
  rw [show 2 * n - (n + i) = n - i by omega] at hrow
  have rj := Range.sub hC0 hr (a := i) (by omega) (d := k - d) (by omega)
  have hF := fib_upper h hC0 rj.1 rj.2 hy
  have hfj := fr_nonneg (n - i) (k - d)
  have hS0 : (0 : ℝ) ≤ size (fun _ => True) (k - d) (n - i) y := by positivity
  calc _ ≤ C * (((subjects n y).filter (fun x => K (n + i) x = d)).card : ℝ) := hlay
    _ ≤ C * ((size (fun _ => True) (k - d) (n - i) y : ℝ) * (3 / 2 * fr (n + i) d)) :=
        mul_le_mul_of_nonneg_left hrow hC
    _ ≤ C * ((3 / 2 * fr (n - i) (k - d)) * (3 / 2 * fr (n + i) d)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_right hF (by positivity)
    _ = 27 / 4 * fr n i * fr (n - i) (k - d) := by rw [hCdef]; field_simp; ring

/-- the flat layer d = i (no odd input in the shifted segment) -/
theorem flat_bound {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {n k y i u : ℕ}
    (hr : Range M0 C0 n k) (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0)
    (hi : 1 ≤ i) (hik : i < k) :
    (((CutProfileTagged.entrySet n y i u).filter (fun x => K (n + i) x = i)).card : ℝ)
      ≤ 3 / 2 * fr n i * (3 * fr (n - i) (k - i) / q (i + 1) + 3 * fr (n - i) (k - i - 1)) := by
  have hkn : k ≤ n := by have := hr.hM; nlinarith
  have hfi := fr_nonneg n i
  obtain ⟨c, hc⟩ := CutProfileTagged.tagged_flat (n := n) (k := k) (i := i) (l := i) (y := y) (u := u)
    (by omega) (by omega) hlo hup (3 / 2 * fr n i) (by positivity) (by
      intro w hw
      have ri := Range.sub hC0 hr (a := 0) (Nat.zero_le _) (d := i) (by omega)
      simp only [Nat.sub_zero] at ri
      exact fib_upper h hC0 ri.1 ri.2 hw)
  have hres := CutProfileResidue.residue_count (i := i) (c := c) (by omega) (k - i - 1) (n - i) y hy
  rw [show k - i - 1 + 1 = k - i by omega] at hres
  have rj := Range.sub hC0 hr (a := i) (by omega) (d := k - i) (by omega)
  have rj1 := Range.sub hC0 hr (a := i) (by omega) (d := k - i - 1) (by omega)
  have hF := fib_upper h hC0 rj.1 rj.2 hy
  have hF1 := fib_upper h hC0 rj1.1 rj1.2 hy
  have hq : (0 : ℝ) < q (i + 1) := by unfold q; positivity
  have hS : (size (S i c) (k - i) (n - i) y : ℝ)
      ≤ 3 * fr (n - i) (k - i) / q (i + 1) + 3 * fr (n - i) (k - i - 1) := by
    rw [div_add' _ _ _ hq.ne', le_div_iff₀ hq]
    nlinarith
  calc _ ≤ (size (S i c) (k - i) (n - i) y : ℝ) * (3 / 2 * fr n i) := hc
    _ ≤ (3 * fr (n - i) (k - i) / q (i + 1) + 3 * fr (n - i) (k - i - 1)) * (3 / 2 * fr n i) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by ring

end CutProfileSharp


/-! Section C: total mass of one label (i,u), n ≥ M k. Built after SharpLabel.lean. -/

namespace CutProfileSharp
open FourthLift Finset
open scoped Classical

noncomputable def ch (m d : ℕ) : ℝ := (m.choose d : ℝ)

theorem scale {E a W s : ℝ} {n i m b k : ℕ} (hk : k ≤ 2 * n) (ha : 0 ≤ a)
    (hE : E ≤ a * fr n i * fr m b) (hs : 1 / 2 * fr (2 * n) k ≤ s)
    (hW : (wt k : ℝ) ≤ W * wt i * wt b) :
    E ≤ s * (2 * a * W) * (ch n i * ch m b / ch (2 * n) k) := by
  have hwk := wt_pos k
  have hwi := wt_pos i
  have hwb := wt_pos b
  have hc : 0 < ch (2 * n) k := by unfold ch; exact_mod_cast Nat.choose_pos hk
  have hci : 0 ≤ ch n i := by unfold ch; positivity
  have hcb : 0 ≤ ch m b := by unfold ch; positivity
  have hW0 : 0 ≤ W := by
    by_contra hneg; push_neg at hneg
    have : W * wt i * wt b < 0 := by
      have := mul_neg_of_neg_of_pos hneg hwi
      exact mul_neg_of_neg_of_pos this hwb
    linarith
  unfold fr at hE hs
  change E ≤ a * (ch n i / wt i) * (ch m b / wt b) at hE
  change 1 / 2 * (ch (2 * n) k / wt k) ≤ s at hs
  have h1 : a * (ch n i / wt i) * (ch m b / wt b) ≤ a * W * (ch n i * ch m b) / wt k := by
    rw [show a * (ch n i / wt i) * (ch m b / wt b) = a * (ch n i * ch m b) / ((wt i : ℝ) * wt b) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) hwk]
    have : a * (ch n i * ch m b) * wt k ≤ a * (ch n i * ch m b) * (W * wt i * wt b) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    nlinarith
  have h2 : a * W * (ch n i * ch m b) / wt k ≤ s * (2 * a * W) * (ch n i * ch m b / ch (2 * n) k) := by
    rw [div_le_iff₀ hwk]
    have hs' : ch (2 * n) k ≤ 2 * s * wt k := by
      have := hs; rw [mul_div_assoc', div_le_iff₀ hwk] at this; linarith
    have hX : 0 ≤ a * W * (ch n i * ch m b) := by positivity
    calc a * W * (ch n i * ch m b) = a * W * (ch n i * ch m b) / ch (2 * n) k * ch (2 * n) k := by
          field_simp
      _ ≤ a * W * (ch n i * ch m b) / ch (2 * n) k * (2 * s * wt k) :=
          mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = _ := by ring
  linarith

theorem geom_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N : ℕ) :
    ∑ t ∈ range N, x ^ (t + 1) ≤ 2 * x := by
  have h : ∀ t, x ^ (t + 1) ≤ x * (1 / 2) ^ t := by
    intro t; rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx t) hx0
  calc ∑ t ∈ range N, x ^ (t + 1) ≤ ∑ t ∈ range N, x * (1 / 2) ^ t := sum_le_sum (fun t _ => h t)
    _ = x * ∑ t ∈ range N, (1 / 2 : ℝ) ^ t := by rw [mul_sum]
    _ ≤ x * 2 := by
        apply mul_le_mul_of_nonneg_left _ hx0
        have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
        rw [this]
        have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
        have e : (((1 : ℝ) / 2) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2) ^ N := by
          field_simp; ring
        rw [e]; linarith
    _ = 2 * x := by ring


/-- the label mass bound: entries ≤ s · C(n,i)C(n-i,k-i)/C(2n,k) · (9/3^i + 324 k/n) -/
theorem label_total {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {n k y i u : ℕ}
    (hr : Range M0 C0 n k) (h14 : 14 * k ≤ n) (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k)
    (hy : y % 3 ≠ 0) (hi : 1 ≤ i) (hik : i < k) :
    (entries n y i u : ℝ) ≤ ((subjects n y).card : ℝ) *
      (ch n i * ch (n - i) (k - i) / ch (2 * n) k) * (9 / 3 ^ i + 324 * ((k : ℝ) / n)) := by
  set s := ((subjects n y).card : ℝ) with hsdef
  set B := ch n i * ch (n - i) (k - i) / ch (2 * n) k with hB
  have hkn : k ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hs := subjects_lower h hC0 hr hlo hup hy
  have hB0 : 0 ≤ B := by rw [hB]; unfold ch; positivity
  have hs0 : 0 ≤ s := by positivity
  set E := CutProfileTagged.entrySet n y i u
  -- decomposition by d = K (n+i)
  have hmaps : ∀ x ∈ E, K (n + i) x ∈ range (k + 1) := by
    intro x hx
    obtain ⟨-, -, -, hK, -⟩ := CutProfileTagged.entry_facts hlo hup x hx
    have := (CutProfileTagged.split_at (n := n) (l := i) (by omega) x).2
    rw [mem_range]; omega
  have hdec : (entries n y i u : ℝ) = ∑ d ∈ range (k + 1), ((E.filter (fun x => K (n + i) x = d)).card : ℝ) := by
    rw [CutProfileTagged.entries_eq, card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
  -- below i: empty
  have hlow : ∀ d, d < i → (E.filter (fun x => K (n + i) x = d)).card = 0 := by
    intro d hd
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hKd
    obtain ⟨-, hKi, -, -, -⟩ := CutProfileTagged.entry_facts hlo hup x hx
    have := (block n i x).2
    omega
  -- x = 3k/(n-k+1)
  set x : ℝ := 3 * k / ((n : ℝ) - k + 1) with hx
  have hnk : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxle : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hnk]
    have : (14 * k : ℝ) ≤ n := by exact_mod_cast h14
    linarith
  have hx6 : 2 * x ≤ 7 * ((k : ℝ) / n) := by
    rw [hx, mul_div_assoc', div_le_iff₀ hnk, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hnpos]
    have : (14 * k : ℝ) ≤ n := by exact_mod_cast h14
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  -- per layer bound
  have hlayer : ∀ d, i < d → d ≤ k →
      ((E.filter (fun x => K (n + i) x = d)).card : ℝ) ≤ s * (81 / 4) * B * x ^ (d - i) := by
    intro d hid hdk
    have hl := layer_bound h hC0 hr hlo hup hy hi hid hdk (u := u)
    have hW := wt_split i (d - i) (k - d) hi
    rw [show i + (d - i) + (k - d) = k by omega] at hW
    have hsc := scale (E := ((E.filter (fun x => K (n + i) x = d)).card : ℝ)) (a := 27 / 4)
      (W := 3 / 2 * 3 ^ (d - i)) (s := s) (n := n) (i := i) (m := n - i) (b := k - d) (k := k)
      (by omega) (by norm_num) hl hs (by linarith)
    have hdown := CutProfileRatios.choose_down (n - i) (k - i) (by omega) (d - i) (by omega)
    rw [show k - i - (d - i) = k - d by omega] at hdown
    have e1 : ((n - i : ℕ) : ℝ) - ((k - i : ℕ) : ℝ) + 1 = (n : ℝ) - k + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [e1] at hdown
    have hchd : ch (n - i) (k - d) ≤ ch (n - i) (k - i) * (((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1)) ^ (d - i) := by
      unfold ch
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      exact hdown
    have hki : ((k - i : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k - i ≤ k)
    have hpowx : (3 : ℝ) ^ (d - i) * (((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1)) ^ (d - i) ≤ x ^ (d - i) := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [hx, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hnk.le
      linarith
    have hci : 0 ≤ ch n i := by unfold ch; positivity
    have hc2 : 0 < ch (2 * n) k := by unfold ch; exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * n)
    calc _ ≤ s * (2 * (27 / 4) * (3 / 2 * 3 ^ (d - i))) * (ch n i * ch (n - i) (k - d) / ch (2 * n) k) := hsc
      _ ≤ s * (2 * (27 / 4) * (3 / 2 * 3 ^ (d - i))) *
            (ch n i * (ch (n - i) (k - i) * (((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1)) ^ (d - i)) / ch (2 * n) k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ hc2.le
          exact mul_le_mul_of_nonneg_left hchd hci
      _ = s * (81 / 4) * B * ((3 : ℝ) ^ (d - i) * (((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1)) ^ (d - i)) := by
          rw [hB]; ring
      _ ≤ s * (81 / 4) * B * x ^ (d - i) := by
          apply mul_le_mul_of_nonneg_left hpowx (by positivity)
  -- flat bound
  have hflat : ((E.filter (fun x => K (n + i) x = i)).card : ℝ) ≤ s * B * (9 / 3 ^ i + 81 * ((k : ℝ) / n)) := by
    have hf := flat_bound h hC0 hr hlo hup hy hi hik (u := u)
    have hq : (0 : ℝ) < q (i + 1) := by unfold q; positivity
    have hj1 : 1 ≤ k - i := by omega
    -- first part
    have hW1 : (wt k : ℝ) ≤ (q (i + 1) / 3 ^ i) * wt i * wt (k - i) := by
      have := wt_q i (k - i) hi hj1
      rw [show i + (k - i) = k by omega] at this
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have p1 := scale (E := 3 / 2 * fr n i * (3 * fr (n - i) (k - i) / q (i + 1))) (a := 9 / 2 / q (i + 1))
      (W := q (i + 1) / 3 ^ i) (s := s) (n := n) (i := i) (m := n - i) (b := k - i) (k := k)
      (by omega) (by positivity) (le_of_eq (by ring)) hs hW1
    -- second part
    have hW2 := wt_split i 1 (k - i - 1) hi
    rw [show i + 1 + (k - i - 1) = k by omega] at hW2
    have p2 := scale (E := 3 / 2 * fr n i * (3 * fr (n - i) (k - i - 1))) (a := 9 / 2)
      (W := 3 / 2 * 3 ^ 1) (s := s) (n := n) (i := i) (m := n - i) (b := k - i - 1) (k := k)
      (by omega) (by positivity) (le_of_eq (by ring)) hs hW2
    have hdown := CutProfileRatios.choose_down (n - i) (k - i) (by omega) 1 (by omega)
    have e1 : ((n - i : ℕ) : ℝ) - ((k - i : ℕ) : ℝ) + 1 = (n : ℝ) - k + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [e1, pow_one, pow_one] at hdown
    have hki : ((k - i : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k - i ≤ k)
    have hch1 : ch (n - i) (k - i - 1) ≤ ch (n - i) (k - i) * (2 * ((k : ℝ) / n)) := by
      unfold ch
      have hc0 : (0 : ℝ) ≤ ((n - i).choose (k - i) : ℝ) := by positivity
      have h2 : ((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1) ≤ 2 * ((k : ℝ) / n) := by
        rw [div_le_iff₀ hnk, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hnpos]
        have : (14 * k : ℝ) ≤ n := by exact_mod_cast h14
        have : (0 : ℝ) ≤ k := by positivity
        nlinarith
      calc ((n - i).choose (k - i - 1) : ℝ)
          = ((n - i).choose (k - i - 1) : ℝ) * ((n : ℝ) - k + 1) / ((n : ℝ) - k + 1) := by field_simp
        _ ≤ ((n - i).choose (k - i) : ℝ) * ((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1) :=
            div_le_div_of_nonneg_right hdown hnk.le
        _ = ((n - i).choose (k - i) : ℝ) * (((k - i : ℕ) : ℝ) / ((n : ℝ) - k + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc0
    have hci : 0 ≤ ch n i := by unfold ch; positivity
    have hc2 : 0 < ch (2 * n) k := by unfold ch; exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * n)
    have p2' : 3 / 2 * fr n i * (3 * fr (n - i) (k - i - 1)) ≤ s * B * (81 * ((k : ℝ) / n)) := by
      calc _ ≤ s * (2 * (9 / 2) * (3 / 2 * 3 ^ 1)) * (ch n i * ch (n - i) (k - i - 1) / ch (2 * n) k) := p2
        _ ≤ s * (2 * (9 / 2) * (3 / 2 * 3 ^ 1)) * (ch n i * (ch (n - i) (k - i) * (2 * ((k : ℝ) / n))) / ch (2 * n) k) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ hc2.le
            exact mul_le_mul_of_nonneg_left hch1 hci
        _ = s * B * (81 * ((k : ℝ) / n)) := by rw [hB]; ring
    have p1' : 3 / 2 * fr n i * (3 * fr (n - i) (k - i) / q (i + 1)) ≤ s * B * (9 / 3 ^ i) := by
      calc _ ≤ s * (2 * (9 / 2 / q (i + 1)) * (q (i + 1) / 3 ^ i)) * (ch n i * ch (n - i) (k - i) / ch (2 * n) k) := p1
        _ = s * B * (9 / 3 ^ i) := by rw [hB]; field_simp
    calc _ ≤ 3 / 2 * fr n i * (3 * fr (n - i) (k - i) / q (i + 1) + 3 * fr (n - i) (k - i - 1)) := hf
      _ = 3 / 2 * fr n i * (3 * fr (n - i) (k - i) / q (i + 1)) + 3 / 2 * fr n i * (3 * fr (n - i) (k - i - 1)) := by ring
      _ ≤ s * B * (9 / 3 ^ i) + s * B * (81 * ((k : ℝ) / n)) := by linarith [p1', p2']
      _ = _ := by ring
  -- assemble
  rw [hdec]
  have hsplit : ∑ d ∈ range (k + 1), ((E.filter (fun x => K (n + i) x = d)).card : ℝ)
      ≤ ∑ d ∈ range (k + 1), ((if d = i then s * B * (9 / 3 ^ i + 81 * ((k : ℝ) / n)) else 0)
          + (if i < d then s * (81 / 4) * B * x ^ (d - i) else 0)) := by
    apply sum_le_sum
    intro d hd
    rw [mem_range] at hd
    rcases lt_trichotomy d i with hdi | hdi | hdi
    · rw [hlow d hdi, if_neg (by omega), if_neg (by omega)]; simp
    · subst hdi; rw [if_pos rfl, if_neg (lt_irrefl _)]; simpa using hflat
    · rw [if_neg (by omega), if_pos hdi, zero_add]; exact hlayer d hdi (by omega)
  have hsum1 : ∑ d ∈ range (k + 1), (if d = i then s * B * (9 / 3 ^ i + 81 * ((k : ℝ) / n)) else 0)
      = s * B * (9 / 3 ^ i + 81 * ((k : ℝ) / n)) := by
    rw [sum_ite_eq']; rw [if_pos (by rw [mem_range]; omega)]
  have hsum2 : ∑ d ∈ range (k + 1), (if i < d then s * (81 / 4) * B * x ^ (d - i) else 0)
      ≤ s * (81 / 4) * B * (2 * x) := by
    rw [show k + 1 = (i + 1) + (k - i) by omega, sum_range_add]
    have z1 : ∑ d ∈ range (i + 1), (if i < d then s * (81 / 4) * B * x ^ (d - i) else 0) = 0 := by
      apply sum_eq_zero; intro d hd; rw [mem_range] at hd; rw [if_neg (by omega)]
    rw [z1, zero_add]
    have z2 : ∀ t ∈ range (k - i), (if i < i + 1 + t then s * (81 / 4) * B * x ^ (i + 1 + t - i) else 0)
        = s * (81 / 4) * B * x ^ (t + 1) := by
      intro t _; rw [if_pos (by omega), show i + 1 + t - i = t + 1 by omega]
    rw [sum_congr rfl z2, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_small hx0 hxle _) (by positivity)
  rw [sum_add_distrib] at hsplit
  have hfin : s * (81 / 4) * B * (2 * x) ≤ s * B * (243 * ((k : ℝ) / n)) := by
    have : s * (81 / 4) * B * (2 * x) = s * B * ((81 / 4) * (2 * x)) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    linarith
  calc _ ≤ _ := hsplit
    _ ≤ s * B * (9 / 3 ^ i + 81 * ((k : ℝ) / n)) + s * B * (243 * ((k : ℝ) / n)) := by
        rw [hsum1]; linarith
    _ = s * B * (9 / 3 ^ i + 324 * ((k : ℝ) / n)) := by ring

end CutProfileSharp


/-! Section C: row masses row_i ≤ 7 s p_i. Built after SharpLabelTotal.lean. -/

namespace CutProfileSharp
open FourthLift Finset
open scoped Classical

noncomputable def pr (n k i : ℕ) : ℝ := ch n i * ch n (k - i) / ch (2 * n) k

theorem pr_nonneg (n k i : ℕ) : 0 ≤ pr n k i := by unfold pr ch; positivity

theorem even_start {n x : ℕ} (hx : 0 < x) (hK : K n x = 0) : x = 2 ^ n * R n x := by
  have hq := quotient n x
  have hlab := label n x
  rw [hK, pow_zero, Nat.div_one] at hq
  rw [hK, pow_zero, Nat.mod_one] at hlab
  have hm : x % 2 ^ n = 0 := by
    by_contra hne
    have := pos (n := n) (Nat.pos_of_ne_zero hne)
    omega
  rw [hq]
  have := Nat.div_add_mod x (2 ^ n)
  omega

theorem row_bound {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {n k y i : ℕ}
    (hr : Range M0 C0 n k) (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0)
    (hik : i ≤ k) :
    ((row n y i).card : ℝ) ≤ ((subjects n y).card : ℝ) * (7 * pr n k i) := by
  have hkn : k ≤ n := by have := hr.hM; nlinarith
  have hs := subjects_lower h hC0 hr hlo hup hy
  have hrow : row n y i = (subjects n y).filter (fun x => K n x = i) := rfl
  have hband := bandEq n k y hlo hup
  rcases Nat.eq_zero_or_pos i with hi0 | hi
  · subst hi0
    -- x ↦ R n x is injective on the even-start row, into the fibre of y at time n with k odd steps
    have hinj : ((subjects n y).filter (fun x => K n x = 0)).card ≤ size (fun _ => True) k n y := by
      apply card_le_card_of_injOn (fun x => R n x)
      · intro x hx
        simp only [coe_filter, Set.mem_setOf_eq] at hx
        obtain ⟨hxs, hK0⟩ := hx
        have hxs' := hxs
        rw [hband, mem] at hxs'
        obtain ⟨hx0, -, hK, hR⟩ := hxs'
        have s := (block n n x)
        rw [show n + n = 2 * n by ring, hK0] at s
        simp only [coe_filter, mem_coe]
        rw [mem]
        refine ⟨pos hx0, trivial, by omega, by rw [← s.1, hR]⟩
      · intro a ha b hb hab
        simp only [coe_filter, Set.mem_setOf_eq] at ha hb
        have ha' := ha.1; have hb' := hb.1
        rw [hband, mem] at ha' hb'
        rw [even_start ha'.1 ha.2, even_start hb'.1 hb.2]
        simp only at hab; rw [hab]
    have ri := Range.sub hC0 hr (a := 0) (Nat.zero_le _) (d := k) (le_refl k)
    simp only [Nat.sub_zero] at ri
    have hF := fib_upper h hC0 ri.1 ri.2 hy
    have hW : (wt k : ℝ) ≤ 1 * wt 0 * wt k := by
      have : (wt 0 : ℝ) = 1 := by unfold wt; simp
      rw [this]; ring_nf; rfl
    have hfr0 : fr n 0 = 1 := by unfold fr wt; simp
    have hsc := scale (E := ((row n y 0).card : ℝ)) (a := 3 / 2) (W := 1) (s := ((subjects n y).card : ℝ))
      (n := n) (i := 0) (m := n) (b := k) (k := k) (by omega) (by norm_num) (by
        rw [hrow, hfr0]
        calc (((subjects n y).filter (fun x => K n x = 0)).card : ℝ) ≤ size (fun _ => True) k n y := by
              exact_mod_cast hinj
          _ ≤ 3 / 2 * fr n k := hF
          _ = 3 / 2 * 1 * fr n k := by ring) hs hW
    have hp : ch n 0 * ch n k / ch (2 * n) k = pr n k 0 := by unfold pr; rw [Nat.sub_zero]
    rw [hp] at hsc
    have hp0 := pr_nonneg n k 0
    have hs0 : (0 : ℝ) ≤ ((subjects n y).card : ℝ) := by positivity
    calc _ ≤ _ := hsc
      _ ≤ _ := by nlinarith
  · have hc := CutProfileRows.cut_row (n := n) (k := k) (y := y) (m := n) (d := i) (by omega) hi hlo hup
      (3 / 2 * fr n i) (by have := fr_nonneg n i; positivity) (by
        intro v hv
        have ri := Range.sub hC0 hr (a := 0) (Nat.zero_le _) (d := i) hik
        simp only [Nat.sub_zero] at ri
        exact fib_upper h hC0 ri.1 ri.2 hv)
    rw [show 2 * n - n = n by omega] at hc
    have rj := Range.sub hC0 hr (a := 0) (Nat.zero_le _) (d := k - i) (by omega)
    simp only [Nat.sub_zero] at rj
    have hF := fib_upper h hC0 rj.1 rj.2 hy
    have hW := wt_split i 0 (k - i) hi
    rw [show i + 0 + (k - i) = k by omega, pow_zero] at hW
    have hfi := fr_nonneg n i
    have hsc := scale (E := ((row n y i).card : ℝ)) (a := 9 / 4) (W := 3 / 2 * 1) (s := ((subjects n y).card : ℝ))
      (n := n) (i := i) (m := n) (b := k - i) (k := k) (by omega) (by norm_num) (by
        rw [hrow]
        calc _ ≤ (size (fun _ => True) (k - i) n y : ℝ) * (3 / 2 * fr n i) := hc
          _ ≤ (3 / 2 * fr n (k - i)) * (3 / 2 * fr n i) := mul_le_mul_of_nonneg_right hF (by positivity)
          _ = 9 / 4 * fr n i * fr n (k - i) := by ring) hs hW
    have hp : ch n i * ch n (k - i) / ch (2 * n) k = pr n k i := rfl
    rw [hp] at hsc
    have hp0 := pr_nonneg n k i
    have hs0 : (0 : ℝ) ≤ ((subjects n y).card : ℝ) := by positivity
    calc _ ≤ _ := hsc
      _ ≤ _ := by nlinarith

end CutProfileSharp


/-! Binomial sums for Section C. Built after SharpRows.lean. -/

namespace CutProfileSharp
open Finset

noncomputable def bb (k i : ℕ) : ℝ := (k.choose i : ℝ) / 2 ^ k

theorem pr_sq_le {n k i : ℕ} (hkn : k ≤ n) (hik : i ≤ k) : (pr n k i) ^ 2 ≤ 2 * (bb k i) ^ 2 := by
  have hs := CutProfileHyper.split_le_binom n i (k - i) (by omega)
  unfold CutProfileHyper.X CutProfileHyper.Y at hs
  rw [show i + (k - i) = k by omega] at hs
  unfold pr bb ch
  have hc : (0 : ℝ) < ((2 * n).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
  have e : 2 * (((k.choose i : ℕ) : ℝ) ^ 2 / (2 ^ k) ^ 2) * ((((2 * n).choose k : ℕ) : ℝ)) ^ 2
      = 2 * ((k.choose i : ℝ) * ((2 * n).choose k : ℝ)) ^ 2 / ((2 : ℝ) ^ k) ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have e2 : ((n.choose i : ℝ) * (n.choose (k - i) : ℝ)) ^ 2 * ((2 : ℝ) ^ k) ^ 2
      = ((n.choose i : ℝ) * (n.choose (k - i) : ℝ) * 2 ^ k) ^ 2 := by ring
  rw [e2]
  exact hs

theorem sum_bb_sq (k : ℕ) : ∑ i ∈ range (k + 1), (bb k i) ^ 2 = ((2 * k).choose k : ℝ) / 4 ^ k := by
  unfold bb
  have h := Nat.sum_range_choose_sq k
  have h' : ∑ i ∈ range (k + 1), ((k.choose i : ℝ)) ^ 2 = ((2 * k).choose k : ℝ) := by
    exact_mod_cast h
  rw [← h', sum_div]
  apply sum_congr rfl; intro i _
  rw [div_pow, ← pow_mul, show (4 : ℝ) ^ k = (2 ^ 2) ^ k by norm_num, ← pow_mul, mul_comm 2 k]

theorem central_sqrt (k : ℕ) : ((2 * k).choose k : ℝ) / 4 ^ k * Real.sqrt k ≤ 1 := by
  have h := CutProfileUpper.centralBinom_sq_upper k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hr : ((3 * k + 1 : ℕ) : ℝ) * (((2 * k).choose k : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ k := by exact_mod_cast h
  push_cast at hr
  set c := ((2 * k).choose k : ℝ)
  have hc : 0 ≤ c := by positivity
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have h16 : (16 : ℝ) ^ k = (4 ^ k) ^ 2 := by rw [← pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk3 : (k : ℝ) ≤ 3 * k + 1 := by linarith
  have hsq : (c / 4 ^ k * Real.sqrt k) ^ 2 ≤ 1 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hk0]
    rw [div_mul_eq_mul_div, div_le_one (by positivity), ← h16]
    nlinarith [sq_nonneg c]
  have h0 : 0 ≤ c / 4 ^ k * Real.sqrt k := by positivity
  exact (pow_le_one_iff_of_nonneg h0 (by norm_num)).mp hsq

theorem choose_tail (k i : ℕ) : (k.choose i : ℝ) ≤ (21 / 20 : ℝ) ^ k * 20 ^ i := by
  have h := add_pow (1 / 20 : ℝ) 1 k
  rw [show (1 / 20 : ℝ) + 1 = 21 / 20 by norm_num] at h
  rcases le_or_gt i k with hik | hik
  · have hterm : (k.choose i : ℝ) * (1 / 20) ^ i ≤ (21 / 20 : ℝ) ^ k := by
      rw [h]
      have := single_le_sum (f := fun m => (1 / 20 : ℝ) ^ m * 1 ^ (k - m) * (k.choose m : ℝ))
        (fun m _ => by positivity) (show i ∈ range (k + 1) by rw [mem_range]; omega)
      simp only [one_pow, mul_one] at this ⊢
      linarith
    have h20 : (20 : ℝ) ^ i * (1 / 20) ^ i = 1 := by rw [← mul_pow]; norm_num
    calc (k.choose i : ℝ) = (k.choose i : ℝ) * (1 / 20) ^ i * 20 ^ i := by
          rw [mul_assoc, mul_comm ((1 / 20 : ℝ) ^ i), h20, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hterm (by positivity)
  · rw [Nat.choose_eq_zero_of_lt hik]; push_cast; positivity

/-- 20 i ≤ k → bb k i ^ 2 ≤ (19/50)^k -/
theorem tail_bb (k i : ℕ) (h : 20 * i ≤ k) : (bb k i) ^ 2 ≤ (19 / 50 : ℝ) ^ k := by
  have hc := choose_tail k i
  have hb : (bb k i) ^ 2 ≤ ((441 / 400 : ℝ) ^ k * 400 ^ i) / 4 ^ k := by
    unfold bb
    rw [div_pow, ← pow_mul, show ((2 : ℝ) ^ (k * 2)) = 4 ^ k by rw [pow_mul']; norm_num]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc (k.choose i : ℝ) ^ 2 ≤ ((21 / 20 : ℝ) ^ k * 20 ^ i) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm i, pow_mul, pow_mul]; norm_num
  -- raise to the 20th power
  have h20 : ((441 / 400 : ℝ) ^ k * 400 ^ i / 4 ^ k) ^ 20 ≤ ((19 / 50 : ℝ) ^ k) ^ 20 := by
    have gen : ∀ A F G : ℝ, (A ^ k * G ^ i / F ^ k) ^ 20 = ((A ^ 20 / F ^ 20) ^ k) * G ^ (20 * i) := by
      intro A F G; ring
    have e1 := gen (441 / 400) 4 400
    have e2 : ((19 / 50 : ℝ) ^ k) ^ 20 = ((19 / 50 : ℝ) ^ 20) ^ k := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, e2]
    have hp : (400 : ℝ) ^ (20 * i) ≤ 400 ^ k := pow_le_pow_right₀ (by norm_num) h
    have hnum : (441 / 400 : ℝ) ^ 20 / 4 ^ 20 * 400 ≤ (19 / 50 : ℝ) ^ 20 := by norm_num
    calc ((441 / 400 : ℝ) ^ 20 / 4 ^ 20) ^ k * 400 ^ (20 * i)
        ≤ ((441 / 400 : ℝ) ^ 20 / 4 ^ 20) ^ k * 400 ^ k :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ((441 / 400 : ℝ) ^ 20 / 4 ^ 20 * 400) ^ k := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hnum k
  have h0 : 0 ≤ (441 / 400 : ℝ) ^ k * 400 ^ i / 4 ^ k := by positivity
  have h1 : (441 / 400 : ℝ) ^ k * 400 ^ i / 4 ^ k ≤ (19 / 50 : ℝ) ^ k :=
    (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (20 : ℕ) ≠ 0)).mp h20
  linarith

theorem bb_symm (k i : ℕ) (hik : i ≤ k) : bb k i = bb k (k - i) := by
  unfold bb; rw [Nat.choose_symm hik]

theorem quad_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    1 + k * x + (k : ℝ) * (k - 1) / 2 * x ^ 2 ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 + x := by linarith
    have hk : (0 : ℝ) ≤ k := by positivity
    have hx3 : 0 ≤ (k : ℝ) * (k - 1) / 2 * x ^ 3 ∨ (k : ℝ) < 1 := by
      rcases le_or_gt 1 (k : ℝ) with h | h
      · left; have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        positivity
      · right; exact h
    have hk1 : k = 0 ∨ 1 ≤ k := by omega
    calc 1 + ((k + 1 : ℕ) : ℝ) * x + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * x ^ 2
        ≤ (1 + k * x + (k : ℝ) * (k - 1) / 2 * x ^ 2) * (1 + x) := by
          push_cast
          rcases hk1 with h0 | h0
          · subst h0; simp
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
            have : 0 ≤ (k : ℝ) * (k - 1) / 2 * x ^ 3 := by
              have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
              positivity
            nlinarith
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih h1

theorem poly_geom (k : ℕ) : ((k : ℝ) + 1) ^ 2 * (5 / 8 : ℝ) ^ k ≤ 16 := by
  have hq := quad_pow (3 / 5) (by norm_num) k
  rw [show (1 : ℝ) + 3 / 5 = 8 / 5 by norm_num] at hq
  have hk : (0 : ℝ) ≤ k := by positivity
  have hp : ((k : ℝ) + 1) ^ 2 ≤ 16 * (8 / 5 : ℝ) ^ k := by nlinarith
  have e : (8 / 5 : ℝ) ^ k * (5 / 8 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc ((k : ℝ) + 1) ^ 2 * (5 / 8 : ℝ) ^ k ≤ 16 * (8 / 5 : ℝ) ^ k * (5 / 8 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    _ = 16 := by rw [mul_assoc, e, mul_one]

theorem ga_ge : (19 / 50 : ℝ) ≤ 5 / 8 * CutProfileUpper.ga := by
  unfold CutProfileUpper.ga
  have h := CutProfileUpper.sqrt3_facts
  have h17 : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith [h.1, Real.sqrt_nonneg 3]
  linarith

/-- tail rows: Σ over 20i < k or 20(k-i) < k of bb² times √k is at most 32 ga^k -/
theorem tail_sum (k : ℕ) :
    (∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2) * Real.sqrt k
      ≤ 16 * CutProfileUpper.ga ^ k := by
  have hterm : ∀ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k),
      (bb k i) ^ 2 ≤ (19 / 50 : ℝ) ^ k := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    rcases hi.2 with h | h
    · exact tail_bb k i (by omega)
    · rw [bb_symm k i (by omega)]; exact tail_bb k (k - i) (by omega)
  have hcard : (((range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k)).card : ℝ) ≤ k + 1 := by
    have := card_filter_le (range (k + 1)) (fun i => 20 * i < k ∨ 20 * (k - i) < k)
    rw [card_range] at this
    exact_mod_cast this
  have hsum : ∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2
      ≤ ((k : ℝ) + 1) * (19 / 50 : ℝ) ^ k := by
    calc _ ≤ ∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (19 / 50 : ℝ) ^ k :=
          sum_le_sum hterm
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsq : Real.sqrt k ≤ (k : ℝ) + 1 := by
    have := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hg := ga_ge
  have hga : 0 ≤ CutProfileUpper.ga := by unfold CutProfileUpper.ga; positivity
  have hpow : (19 / 50 : ℝ) ^ k ≤ (5 / 8 : ℝ) ^ k * CutProfileUpper.ga ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) hg k
  have hS0 : 0 ≤ ∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hpg := poly_geom k
  calc _ ≤ ((k : ℝ) + 1) * (19 / 50 : ℝ) ^ k * ((k : ℝ) + 1) :=
        mul_le_mul hsum hsq (Real.sqrt_nonneg _) (by positivity)
    _ ≤ ((k : ℝ) + 1) * ((5 / 8 : ℝ) ^ k * CutProfileUpper.ga ^ k) * ((k : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (((k : ℝ) + 1) ^ 2 * (5 / 8 : ℝ) ^ k) * CutProfileUpper.ga ^ k := by ring
    _ ≤ 16 * CutProfileUpper.ga ^ k := mul_le_mul_of_nonneg_right hpg (pow_nonneg hga k)

end CutProfileSharp


/-! Section C assembly: the sharp band n ≥ M k. Built after SharpSums.lean. -/

namespace CutProfileSharp
open FourthLift Finset
open scoped Classical

/-- same expression as CutProfileMain.Pc (RA4) -/
noncomputable def Pcs (n y : ℕ) : ℝ :=
  ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ) /
    ((subjects n y).card : ℝ) ^ 2

theorem mid_exp {n k i : ℕ} (hn : 0 < n) (h1 : k ≤ 20 * i) (h2 : k ≤ 20 * (k - i)) (hik : i ≤ k) :
    Real.exp (-(i : ℝ) * ((k - i : ℕ) : ℝ) / n) ≤ Real.exp (-((1 : ℝ) / 22) * (k : ℝ) ^ 2 / n) := by
  apply Real.exp_le_exp.mpr
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_sub hik]
  have a1 : (k : ℝ) ≤ 20 * i := by exact_mod_cast h1
  have a2 : (k : ℝ) ≤ 20 * ((k : ℝ) - i) := by
    have : ((k - i : ℕ) : ℝ) = (k : ℝ) - i := by rw [Nat.cast_sub hik]
    have h2' : (k : ℝ) ≤ 20 * ((k - i : ℕ) : ℝ) := by exact_mod_cast h2
    rw [this] at h2'; exact h2'
  have key : (1 : ℝ) / 22 * (k : ℝ) ^ 2 ≤ (i : ℝ) * ((k : ℝ) - i) := by nlinarith
  rw [div_le_div_iff_of_pos_right hnr]
  linarith

theorem sharp_core {M0 : ℕ} {C0 : ℝ} (h : Isb M0 C0) (hC0 : 0 ≤ C0) {n k y : ℕ}
    (hr : Range M0 C0 n k) (h14 : 14 * k ≤ n) (hk : 40 ≤ k) (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k)
    (hy : y % 3 ≠ 0) :
    Pcs n y * Real.sqrt k ≤ 3458 * CutProfileUpper.ga ^ k
      + 4536 * ((k : ℝ) / n * Real.exp (-((1 : ℝ) / 22) * (k : ℝ) ^ 2 / n)) := by
  have hkn : k ≤ n := by omega
  have hn : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set s := ((subjects n y).card : ℝ) with hsdef
  have hs := subjects_lower h hC0 hr hlo hup hy
  have hspos : 0 < s := lt_of_lt_of_le (by have := fr_pos (show k ≤ 2 * n by omega); linarith) hs
  have hband := bandEq n k y hlo hup
  have hK : ∀ x ∈ subjects n y, K (2 * n) x = k := by
    intro x hx; rw [hband, mem] at hx; exact hx.2.2.1
  set Ex := Real.exp (-((1 : ℝ) / 22) * (k : ℝ) ^ 2 / n) with hEx
  set t := (k : ℝ) / n with ht
  have ht0 : 0 ≤ t := by positivity
  have hEx0 : 0 ≤ Ex := by positivity
  -- per layer energy bound
  set mid : ℕ → Prop := fun i => k ≤ 20 * i ∧ k ≤ 20 * (k - i) with hmid
  have hlayer : ∀ i ∈ range (k + 1), energy n y i / s ^ 2
      ≤ (if mid i then 63 * (pr n k i) ^ 2 / 3 ^ i + 2268 * t * Ex * (pr n k i) ^ 2 else 0)
        + (if mid i then 0 else 49 * (pr n k i) ^ 2) := by
    intro i hi
    rw [mem_range] at hi
    have hrow := row_bound h hC0 hr hlo hup hy (i := i) (by omega)
    have hp0 := pr_nonneg n k i
    have hsq := (rowSq n y i).2
    have hs2 : 0 < s ^ 2 := by positivity
    by_cases hm : mid i
    · rw [if_pos hm, if_pos hm, add_zero]
      obtain ⟨m1, m2⟩ := hm
      have hi1 : 1 ≤ i := by omega
      have hik : i < k := by omega
      set Bi := ch n i * ch (n - i) (k - i) / ch (2 * n) k with hBi
      have hBle : Bi ≤ pr n k i * Real.exp (-(i : ℝ) * ((k - i : ℕ) : ℝ) / n) := by
        have hsh := CutProfileRatios.choose_shift_exp n i (k - i) (by omega) hn
        have hc2 : 0 < ch (2 * n) k := by unfold ch; exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * n)
        rw [hBi]; unfold pr
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hc2.le
        have hci : 0 ≤ ch n i := by unfold ch; positivity
        calc ch n i * ch (n - i) (k - i) ≤ ch n i * (ch n (k - i) * Real.exp (-(i : ℝ) * ((k - i : ℕ) : ℝ) / n)) := by
              apply mul_le_mul_of_nonneg_left _ hci; unfold ch; exact hsh
          _ = _ := by ring
      have he := mid_exp hn m1 m2 (by omega)
      have hBle2 : Bi ≤ pr n k i * Ex := le_trans hBle (mul_le_mul_of_nonneg_left he hp0)
      have hent : ∀ u, (entries n y i u : ℝ) ≤ s * Bi * (9 / 3 ^ i + 324 * t) := by
        intro u; exact label_total h hC0 hr h14 hlo hup hy hi1 hik
      have he2 := hsq _ hent
      have hfac : 0 ≤ 9 / 3 ^ i + 324 * t := by positivity
      have hB0 : 0 ≤ Bi := by rw [hBi]; unfold ch; positivity
      calc energy n y i / s ^ 2 ≤ ((row n y i).card : ℝ) * (s * Bi * (9 / 3 ^ i + 324 * t)) / s ^ 2 :=
            div_le_div_of_nonneg_right he2 hs2.le
        _ ≤ (s * (7 * pr n k i)) * (s * (pr n k i * Ex) * (9 / 3 ^ i + 324 * t)) / s ^ 2 := by
            apply div_le_div_of_nonneg_right _ hs2.le
            apply mul_le_mul hrow _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right _ hfac
            exact mul_le_mul_of_nonneg_left hBle2 hspos.le
        _ = 7 * pr n k i * (pr n k i * Ex) * (9 / 3 ^ i + 324 * t) := by field_simp
        _ ≤ 63 * (pr n k i) ^ 2 / 3 ^ i + 2268 * t * Ex * (pr n k i) ^ 2 := by
            have hE1 : Ex ≤ 1 := by
              rw [hEx]; apply Real.exp_le_one_iff.mpr
              have : (0 : ℝ) ≤ (1 : ℝ) / 22 * (k : ℝ) ^ 2 / n := by positivity
              rw [neg_mul, neg_div]; linarith
            have h3 : (0 : ℝ) < 3 ^ i := by positivity
            have e : 7 * pr n k i * (pr n k i * Ex) * (9 / 3 ^ i + 324 * t)
                = 63 * (pr n k i) ^ 2 * Ex / 3 ^ i + 2268 * t * Ex * (pr n k i) ^ 2 := by ring
            rw [e]
            have : 63 * (pr n k i) ^ 2 * Ex / 3 ^ i ≤ 63 * (pr n k i) ^ 2 / 3 ^ i := by
              apply div_le_div_of_nonneg_right _ h3.le
              have : 0 ≤ 63 * (pr n k i) ^ 2 := by positivity
              nlinarith
            linarith
    · rw [if_neg hm, if_neg hm, zero_add]
      have hent : ∀ u, (entries n y i u : ℝ) ≤ ((row n y i).card : ℝ) := by
        intro u; unfold entries; exact_mod_cast card_filter_le _ _
      have he2 := hsq _ hent
      have hr0 : (0 : ℝ) ≤ ((row n y i).card : ℝ) := by positivity
      calc energy n y i / s ^ 2 ≤ ((row n y i).card : ℝ) * ((row n y i).card : ℝ) / s ^ 2 :=
            div_le_div_of_nonneg_right he2 hs2.le
        _ ≤ (s * (7 * pr n k i)) * (s * (7 * pr n k i)) / s ^ 2 := by
            apply div_le_div_of_nonneg_right _ hs2.le
            exact mul_le_mul hrow hrow hr0 (by positivity)
        _ = 49 * (pr n k i) ^ 2 := by field_simp; ring
  -- P as a sum over layers
  have hP : Pcs n y = ∑ i ∈ range (k + 1), energy n y i / s ^ 2 := by
    unfold Pcs
    have := splitEnergy n k y hK
    rw [show (((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2))
      = ((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2) from rfl]
    rw [this, sum_div]
  have hsum := sum_le_sum hlayer
  rw [sum_add_distrib] at hsum
  -- the three sums
  have hpb : ∀ i ∈ range (k + 1), (pr n k i) ^ 2 ≤ 2 * (bb k i) ^ 2 := by
    intro i hi; rw [mem_range] at hi; exact pr_sq_le hkn (by omega)
  have S1 : ∑ i ∈ range (k + 1), (if mid i then 63 * (pr n k i) ^ 2 / 3 ^ i + 2268 * t * Ex * (pr n k i) ^ 2 else 0)
      ≤ 126 * ∑ i ∈ range (k + 1), (bb k i) ^ 2 / 3 ^ i + 4536 * t * Ex * ∑ i ∈ range (k + 1), (bb k i) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro i hi
    have hp := hpb i hi
    have h3 : (0 : ℝ) < 3 ^ i := by positivity
    have hb : 0 ≤ (bb k i) ^ 2 := sq_nonneg _
    have hq0 : 0 ≤ (pr n k i) ^ 2 := sq_nonneg _
    have htE : 0 ≤ t * Ex := by positivity
    split_ifs
    · have a1 : 63 * (pr n k i) ^ 2 / 3 ^ i ≤ 126 * ((bb k i) ^ 2 / 3 ^ i) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right h3]; linarith
      have a2 : 2268 * t * Ex * (pr n k i) ^ 2 ≤ 4536 * t * Ex * (bb k i) ^ 2 := by nlinarith
      linarith
    · have : 0 ≤ 126 * ((bb k i) ^ 2 / 3 ^ i) := by positivity
      have : 0 ≤ 4536 * t * Ex * (bb k i) ^ 2 := by positivity
      linarith
  have S2 : ∑ i ∈ range (k + 1), (if mid i then 0 else 49 * (pr n k i) ^ 2)
      ≤ 98 * ∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2 := by
    rw [mul_sum, sum_filter]
    apply sum_le_sum; intro i hi
    have hp := hpb i hi
    by_cases hm : mid i
    · rw [if_pos hm]
      have : ¬ (20 * i < k ∨ 20 * (k - i) < k) := by
        obtain ⟨m1, m2⟩ := hm; omega
      rw [if_neg this]
    · rw [if_neg hm]
      have : (20 * i < k ∨ 20 * (k - i) < k) := by
        simp only [hmid, not_and_or, not_le] at hm; omega
      rw [if_pos this]; linarith
  have hT := tail_sum k
  have hU := CutProfileUpper.bin_sq_upper k (by omega)
  have hCb := central_sqrt k
  rw [← sum_bb_sq] at hCb
  have hU' : (∑ i ∈ range (k + 1), (bb k i) ^ 2 / 3 ^ i) * Real.sqrt k ≤ 15 * CutProfileUpper.ga ^ k := by
    have e : ∑ i ∈ range (k + 1), (bb k i) ^ 2 / 3 ^ i
        = ∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i := rfl
    rw [e]; exact hU
  have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  rw [hP]
  have htot : (∑ i ∈ range (k + 1), energy n y i / s ^ 2)
      ≤ 126 * ∑ i ∈ range (k + 1), (bb k i) ^ 2 / 3 ^ i + 4536 * t * Ex * ∑ i ∈ range (k + 1), (bb k i) ^ 2
        + 98 * ∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2 := by
    linarith
  have hga : 0 ≤ CutProfileUpper.ga ^ k := by unfold CutProfileUpper.ga; positivity
  calc (∑ i ∈ range (k + 1), energy n y i / s ^ 2) * Real.sqrt k
      ≤ (126 * ∑ i ∈ range (k + 1), (bb k i) ^ 2 / 3 ^ i + 4536 * t * Ex * ∑ i ∈ range (k + 1), (bb k i) ^ 2
        + 98 * ∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2)
          * Real.sqrt k := mul_le_mul_of_nonneg_right htot hsk
    _ = 126 * ((∑ i ∈ range (k + 1), (bb k i) ^ 2 / 3 ^ i) * Real.sqrt k)
        + 4536 * t * Ex * ((∑ i ∈ range (k + 1), (bb k i) ^ 2) * Real.sqrt k)
        + 98 * ((∑ i ∈ (range (k + 1)).filter (fun i => 20 * i < k ∨ 20 * (k - i) < k), (bb k i) ^ 2)
          * Real.sqrt k) := by ring
    _ ≤ 126 * (15 * CutProfileUpper.ga ^ k) + 4536 * t * Ex * 1 + 98 * (16 * CutProfileUpper.ga ^ k) := by
        have htE : 0 ≤ 4536 * t * Ex := by positivity
        have h1 := mul_le_mul_of_nonneg_left hU' (by norm_num : (0 : ℝ) ≤ 126)
        have h2 := mul_le_mul_of_nonneg_left hCb htE
        have h3 := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 98)
        linarith
    _ = 3458 * CutProfileUpper.ga ^ k + 4536 * (t * Ex) := by ring

/-- the sharp band: every n ≥ M k -/
theorem sharp_band : ∃ M : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K0 : ℕ,
    ∀ n k y : ℕ, K0 ≤ k → M * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 →
      Pcs n y * Real.sqrt k ≤ C * (CutProfileUpper.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
  obtain ⟨M0, C0, hM0, hC0, h⟩ := isb_holds
  refine ⟨M0 + 2 + 14 + 2 * ⌈C0⌉₊ + 1, 1 / 22, 4536, by norm_num, by norm_num, 40, ?_⟩
  intro n k y hk hn hlo hup hy
  have hC0' : 0 ≤ C0 := by linarith
  have hr : Range M0 C0 n k := by
    constructor
    · nlinarith
    · have hc := Nat.le_ceil C0
      have : ((M0 + 2 + 14 + 2 * ⌈C0⌉₊ + 1) * k : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at this
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hM0r : (0 : ℝ) ≤ M0 := by positivity
      nlinarith
  have h14 : 14 * k ≤ n := by nlinarith
  have := sharp_core h hC0' hr h14 hk hlo hup hy
  have hga : 0 ≤ CutProfileUpper.ga ^ k := by unfold CutProfileUpper.ga; positivity
  calc _ ≤ _ := this
    _ ≤ 4536 * CutProfileUpper.ga ^ k + 4536 * ((k : ℝ) / n * Real.exp (-((1 : ℝ) / 22) * (k : ℝ) ^ 2 / n)) := by
        linarith
    _ = _ := by ring

end CutProfileSharp



namespace CutProfileDecay
open Finset

theorem cube_root_tilt (x : ℝ) (hx0 : 5 / 6 ≤ x) (hx1 : x < 1) :
    ∃ t : ℝ, 94 / 100 ≤ t ∧ t < 1 ∧ t ^ 3 = x := by
  have hxpos : 0 ≤ x := by linarith
  refine ⟨x ^ ((1 : ℝ) / 3), ?_, ?_, ?_⟩
  · have h3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos]; norm_num
    by_contra h
    push_neg at h
    have h0 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hxpos _
    have : (x ^ ((1 : ℝ) / 3)) ^ 3 < (94 / 100 : ℝ) ^ 3 := by
      apply pow_lt_pow_left₀ h h0 (by norm_num)
    rw [h3] at this; norm_num at this; linarith
  · have h3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos]; norm_num
    by_contra h
    push_neg at h
    have : (1 : ℝ) ^ 3 ≤ (x ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [h3] at this; norm_num at this; linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos]; norm_num

set_option maxHeartbeats 2000000 in
theorem merge_general {n i : ℕ} {A B : ℝ} (hb : 0 ≤ B) (hi : 1 ≤ i) (hn : 20 * i ≤ n)
    (lower : (((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) ≤ 100 * B)
    (upper : ∀ t : ℝ, 94 / 100 ≤ t → t < 1 →
      A * t ^ n ≤ 100 * (t * (1 - (1 - t) / 4) * (1 / (1 - t ^ 3))) ^ i) :
    A ≤ 20000 * ((n : ℝ) + 1) * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) * B := by
  set H := (n + 3 * i / 2 + i / 2) / 3 with hHdef
  have hH1 : n + 2 * i ≤ 3 * H + 3 := by omega
  have hH2 : 3 * H ≤ n + 2 * i := by omega
  have hH6 : 6 * i ≤ H := by omega
  have hiH : i < H := by omega
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hH6R : 6 * (i : ℝ) ≤ H := by exact_mod_cast hH6
  set x : ℝ := 1 - (i : ℝ) / H with hx
  have hx0 : 5 / 6 ≤ x := by
    rw [hx]; have : (i : ℝ) / H ≤ 1 / 6 := by rw [div_le_iff₀ hHpos]; linarith
    linarith
  have hx1 : x < 1 := by rw [hx]; have : 0 < (i : ℝ) / H := by positivity
                         linarith
  obtain ⟨t, ht0, ht1, ht3⟩ := cube_root_tilt x hx0 hx1
  have htpos : 0 < t := by linarith
  have hmode := FourthLift.Short.mode (H := H) (i := i) (by omega) hiH htpos ht3
  have hup := upper t ht0 ht1
  set q : ℝ := 1 - (1 - t) / 4 with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hD : 0 < 1 - t ^ 3 := by rw [ht3]; linarith
  -- (1/(1-t^3))^i ≤ (H+1) * 100 B * (t^3)^(H-i)
  have hcb : (1 / (1 - t ^ 3)) ^ i ≤ ((H : ℝ) + 1) * (100 * B) * (t ^ 3) ^ (H - i) := by
    calc (1 / (1 - t ^ 3)) ^ i ≤ ((H : ℝ) + 1) * H.choose i * (t ^ 3) ^ (H - i) := hmode
      _ ≤ ((H : ℝ) + 1) * (100 * B) * (t ^ 3) ^ (H - i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left lower (by positivity)
  have hA : A * t ^ n ≤ 10000 * ((H : ℝ) + 1) * B * q ^ i * t ^ (3 * H - 2 * i) := by
    have e1 : (t * q * (1 / (1 - t ^ 3))) ^ i = t ^ i * q ^ i * (1 / (1 - t ^ 3)) ^ i := by
      rw [mul_pow, mul_pow]
    have e2 : t ^ i * (t ^ 3) ^ (H - i) = t ^ (3 * H - 2 * i) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc A * t ^ n ≤ 100 * (t * q * (1 / (1 - t ^ 3))) ^ i := hup
      _ = 100 * (t ^ i * q ^ i) * (1 / (1 - t ^ 3)) ^ i := by rw [e1]; ring
      _ ≤ 100 * (t ^ i * q ^ i) * (((H : ℝ) + 1) * (100 * B) * (t ^ 3) ^ (H - i)) :=
          mul_le_mul_of_nonneg_left hcb (by positivity)
      _ = 10000 * ((H : ℝ) + 1) * B * q ^ i * (t ^ i * (t ^ 3) ^ (H - i)) := by ring
      _ = _ := by rw [e2]
  -- t^(3H-2i) ≤ t^(n-3)
  have hpow : t ^ (3 * H - 2 * i) ≤ t ^ (n - 3) :=
    pow_le_pow_of_le_one htpos.le ht1.le (by omega)
  have htn : t ^ n = t ^ (n - 3) * t ^ 3 := by rw [← pow_add]; congr 1; omega
  have htn3 : 0 < t ^ (n - 3) := by positivity
  set K' := 10000 * ((H : ℝ) + 1) * B * q ^ i with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hA2 : A * t ^ 3 ≤ K' := by
    have : A * t ^ 3 * t ^ (n - 3) ≤ K' * t ^ (n - 3) := by
      calc A * t ^ 3 * t ^ (n - 3) = A * t ^ n := by rw [htn]; ring
        _ ≤ K' * t ^ (3 * H - 2 * i) := hA
        _ ≤ K' * t ^ (n - 3) := mul_le_mul_of_nonneg_left hpow hK'0
    exact le_of_mul_le_mul_right this htn3
  have hA3 : A ≤ 6 / 5 * K' := by
    rw [ht3] at hA2
    rcases le_or_gt A 0 with h | h
    · nlinarith
    · nlinarith
  -- q^i ≤ exp(-i^2/(12 H))
  have h1t : (i : ℝ) / H ≤ 3 * (1 - t) := by
    have : 1 - t ^ 3 = (1 - t) * (1 + t + t ^ 2) := by ring
    have h' : 1 - t ^ 3 = (i : ℝ) / H := by rw [ht3, hx]; ring
    rw [← h', this]
    have : 1 + t + t ^ 2 ≤ 3 := by nlinarith
    have : 0 ≤ 1 - t := by linarith
    nlinarith
  have hqexp : q ^ i ≤ Real.exp (-((i : ℝ) ^ 2 / (12 * H))) := by
    have hq1 : q ≤ Real.exp (-((1 - t) / 4)) := by
      have := Real.add_one_le_exp (-((1 - t) / 4)); rw [hq]; linarith
    calc q ^ i ≤ (Real.exp (-((1 - t) / 4))) ^ i := pow_le_pow_left₀ hq0 hq1 i
      _ = Real.exp (i * (-((1 - t) / 4))) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have : (i : ℝ) ^ 2 / (12 * H) = (i : ℝ) * ((i : ℝ) / H / 12) := by field_simp
          rw [this]
          have : (i : ℝ) / H / 12 ≤ (1 - t) / 4 := by linarith
          nlinarith
  have hnR : (20 : ℝ) * i ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h12 : 12 * (H : ℝ) ≤ 5 * n := by
    have : 3 * (H : ℝ) ≤ n + 2 * i := by exact_mod_cast hH2
    linarith
  have hexp2 : Real.exp (-((i : ℝ) ^ 2 / (12 * H))) ≤ Real.exp (-((i : ℝ) ^ 2 / (5 * n))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) h12
  have hHn : (H : ℝ) + 1 ≤ n + 1 := by
    have : 3 * (H : ℝ) ≤ n + 2 * i := by exact_mod_cast hH2
    linarith
  have hE0 : 0 ≤ Real.exp (-((i : ℝ) ^ 2 / (5 * n))) := (Real.exp_pos _).le
  calc A ≤ 6 / 5 * K' := hA3
    _ = 12000 * ((H : ℝ) + 1) * B * q ^ i := by rw [hK']; ring
    _ ≤ 12000 * ((n : ℝ) + 1) * B * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) := by
        have hqi : q ^ i ≤ Real.exp (-((i : ℝ) ^ 2 / (5 * n))) := le_trans hqexp hexp2
        have hq0' : 0 ≤ q ^ i := by positivity
        have : ((H : ℝ) + 1) * B * q ^ i ≤ ((n : ℝ) + 1) * B * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hHn hb) hqi hq0' (by positivity)
        nlinarith
    _ ≤ _ := by
        have : 0 ≤ ((n : ℝ) + 1) * B * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) := by positivity
        nlinarith

end CutProfileDecay

namespace CutProfileDecay
open FourthLift

/-- Fibre ratio with the cut moved by floor(3i/2): polynomial loss times exp(-i^2/(5n)). -/
theorem ratio_general {n i j w z : ℕ} (hi : 100 ≤ i) (hij : i ≤ j) (hjn : 20 * j ≤ n)
    (hw : w % 3 ≠ 0) (hz : z % 3 ≠ 0) :
    (size (fun _ => True) i n w : ℝ) ≤
      20000 * ((n : ℝ) + 1) * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) *
        size (fun _ => True) j (n + 3 * i / 2) z := by
  have hj100 : 100 ≤ j := le_trans hi hij
  have hjn' : 20 * j ≤ n + 3 * i / 2 := by omega
  have hlow := FourthLift.Short.sharp_lower hj100 hjn' hz
  have hmono := FourthLift.Short.chooseMono (n := n + 3 * i / 2) hjn' hij
  apply merge_general (by positivity) (by omega) (by omega)
  · have : (((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) ≤
        (((n + 3 * i / 2 + j / 2) / 3).choose j : ℝ) := by exact_mod_cast hmono
    linarith
  · intro t ht htu
    exact FourthLift.Short.sharp_upper ht htu n i w (by omega) hw

end CutProfileDecay

namespace CutProfileDecay
open FourthLift Finset

/-- sharp_upper + mode: a fibre is at most polynomial times its binomial profile. -/
theorem size_upper {n i v : ℕ} (hi : 1 ≤ i) (hn : 20 * i ≤ n) (hv : v % 3 ≠ 0) :
    (size (fun _ => True) i n v : ℝ) ≤
      200 * ((n : ℝ) + 1) * (((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) := by
  have h := merge_general (A := size (fun _ => True) i n v)
    (B := (((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) / 100) (by positivity) hi hn
    (by linarith) (fun t ht htu => FourthLift.Short.sharp_upper ht htu n i v (by omega) hv)
  have he : Real.exp (-((i : ℝ) ^ 2 / (5 * n))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : (0 : ℝ) ≤ (i : ℝ) ^ 2 / (5 * n) := by positivity
    linarith
  have hc : (0 : ℝ) ≤ (((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) := by positivity
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc (size (fun _ => True) i n v : ℝ)
      ≤ 20000 * ((n : ℝ) + 1) * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) *
          ((((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) / 100) := h
    _ ≤ 20000 * ((n : ℝ) + 1) * 1 * ((((n + 3 * i / 2 + i / 2) / 3).choose i : ℝ) / 100) := by
        gcongr
    _ = _ := by ring

theorem choose_ratio {a b c i j : ℕ} {A Bv : ℝ} (ha : (a : ℝ) ≤ A) (hb : (b : ℝ) ≤ A)
    (hB0 : 0 < Bv) (hc : Bv ≤ ((c + 1 - (i + j) : ℕ) : ℝ)) :
    (a.choose i : ℝ) * (b.choose j : ℝ) ≤
      ((i + j).choose i : ℝ) * (A / Bv) ^ (i + j) * (c.choose (i + j) : ℝ) := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) i a
  have h2 := Nat.choose_le_pow_div (α := ℝ) j b
  have h3 := Nat.pow_le_choose (α := ℝ) (i + j) c
  have hA0 : 0 ≤ A := le_trans (Nat.cast_nonneg _) ha
  have hfi : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hfj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfk : (0 : ℝ) < ((i + j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfac : ((i + j).choose i : ℝ) * i.factorial * j.factorial = (i + j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hai : (a : ℝ) ^ i ≤ A ^ i := pow_le_pow_left₀ (Nat.cast_nonneg _) ha i
  have hbj : (b : ℝ) ^ j ≤ A ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hb j
  have hBk : Bv ^ (i + j) ≤ (((c + 1 - (i + j) : ℕ) : ℝ)) ^ (i + j) :=
    pow_le_pow_left₀ hB0.le hc _
  have hc' : Bv ^ (i + j) / ((i + j).factorial : ℝ) ≤ (c.choose (i + j) : ℝ) := by
    refine le_trans ?_ h3
    push_cast at hBk ⊢
    exact div_le_div_of_nonneg_right hBk hfk.le
  have hab : (a.choose i : ℝ) * (b.choose j : ℝ) ≤ A ^ i / i.factorial * (A ^ j / j.factorial) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact le_trans h1 (div_le_div_of_nonneg_right (by exact_mod_cast hai) hfi.le)
    · exact le_trans h2 (div_le_div_of_nonneg_right (by exact_mod_cast hbj) hfj.le)
  have key : A ^ i / i.factorial * (A ^ j / j.factorial) =
      ((i + j).choose i : ℝ) * (A / Bv) ^ (i + j) * (Bv ^ (i + j) / ((i + j).factorial : ℝ)) := by
    have hC : (0 : ℝ) < ((i + j).choose i : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right i j)
    rw [← hfac, div_pow, pow_add]
    field_simp
  rw [key] at hab
  calc _ ≤ _ := hab
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hc'
        positivity

theorem choose_half (k i : ℕ) : (k.choose i : ℝ) ≤ 2 ^ i * (3 / 2 : ℝ) ^ k := by
  rcases le_or_gt i k with hik | hik
  · have h := add_pow (1 / 2 : ℝ) 1 k
    have hterm : (1 / 2 : ℝ) ^ i * 1 ^ (k - i) * (k.choose i : ℝ) ≤ (1 / 2 + 1) ^ k := by
      rw [h]
      apply single_le_sum (f := fun m => (1 / 2 : ℝ) ^ m * 1 ^ (k - m) * (k.choose m : ℝ))
        (fun m _ => by positivity) (by simp; omega)
    rw [one_pow, mul_one] at hterm
    have e : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    rw [e] at hterm
    have h2 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) i]
  · rw [Nat.choose_eq_zero_of_lt hik]; push_cast; positivity

end CutProfileDecay

namespace CutProfileDecay
open FourthLift Finset

theorem subjects_size (n k y : ℕ) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) :
    size (fun _ => True) k (2 * n) y = (subjects n y).card := by
  rw [bandEq n k y hl hu]; rfl

theorem subjects_lower {n k y : ℕ} (hk : 100 ≤ k) (hn : 20 * k ≤ n) (hl : 3 ^ k < y)
    (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    ((((2 * n + k / 2) / 3).choose k : ℕ) : ℝ) ≤ 100 * (subjects n y).card := by
  have h := FourthLift.Short.sharp_lower hk (show 20 * k ≤ 2 * n by omega) hy
  rw [subjects_size n k y hl hu] at h
  exact h

theorem row_zero_le (n k y : ℕ) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) :
    ((subjects n y).filter (fun x => K n x = 0)).card ≤ size (fun _ => True) k n y := by
  have hband := bandEq n k y hl hu
  apply card_le_card_of_injOn (fun x => R n x)
  · intro x hx
    simp only [coe_filter, Set.mem_setOf_eq] at hx
    obtain ⟨hxS, hK0⟩ := hx
    rw [hband, mem] at hxS
    obtain ⟨hx0, -, hK, hR⟩ := hxS
    have hb := block n n x
    rw [show n + n = 2 * n by ring] at hb
    show R n x ∈ fiber (fun _ => True) k n y
    rw [mem]
    refine ⟨pos hx0, trivial, ?_, ?_⟩
    · rw [hb.2, hK0] at hK; omega
    · rw [← hb.1, hR]
  · have key : ∀ x, K n x = 0 → 0 < x → x = 2 ^ n * R n x := by
      intro x hK hx
      obtain ⟨h1, h2⟩ := divide_shift n x
      have hlab := label n x
      rw [hK, pow_zero, Nat.mod_one] at hlab
      have hmod : x % 2 ^ n = 0 := by
        by_contra hne
        have := pos (n := n) (Nat.pos_of_ne_zero hne)
        omega
      rw [← h1, hK, pow_zero, one_mul, hmod] at h2
      have hR0 : R n 0 = 0 := by
        have := hlab; rw [hmod] at this; exact this
      rw [hR0, zero_add] at h2
      rw [h2]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
    intro x hx x' hx' he
    simp only [coe_filter, Set.mem_setOf_eq] at hx hx'
    have hx0 : 0 < x := by have := hx.1; rw [hband, mem] at this; exact this.1
    have hx0' : 0 < x' := by have := hx'.1; rw [hband, mem] at this; exact this.1
    rw [key x hx.2 hx0, key x' hx'.2 hx0']
    simp only at he; rw [he]

theorem tiny_row {n k i y : ℕ} (hk : 100 ≤ k) (hik : i < k) (hn : 20 * k ≤ n)
    (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    (((subjects n y).filter (fun x => K n x = i)).card : ℝ) ≤
      4000000 * ((n : ℝ) + 1) ^ 2 * 2 ^ i * (33 / 37 : ℝ) ^ k * (subjects n y).card := by
  obtain ⟨j, hj⟩ : ∃ j, i + j = k := ⟨k - i, by omega⟩
  have hj1 : 1 ≤ j := by omega
  set Hi := (n + 3 * i / 2 + i / 2) / 3 with hHi
  set Hj := (n + 3 * j / 2 + j / 2) / 3 with hHj
  set Hk := (2 * n + k / 2) / 3 with hHk
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hs := subjects_lower hk hn hl hu hy
  -- the row is at most (size j n y) * (max size i n v)
  have hrow : (((subjects n y).filter (fun x => K n x = i)).card : ℝ) ≤
      (size (fun _ => True) j n y : ℝ) * (200 * ((n : ℝ) + 1) * (Hi.choose i : ℝ)) := by
    rcases Nat.eq_zero_or_pos i with h0 | hipos
    · subst h0
      have h1 := row_zero_le n k y hl hu
      have hjk : j = k := by omega
      rw [hjk]
      have : (1 : ℝ) ≤ 200 * ((n : ℝ) + 1) * ((Hi.choose 0 : ℕ) : ℝ) := by
        rw [Nat.choose_zero_right]; push_cast; nlinarith
      have h1' : (((subjects n y).filter (fun x => K n x = 0)).card : ℝ) ≤
          (size (fun _ => True) k n y : ℝ) := by exact_mod_cast h1
      have hz : (0 : ℝ) ≤ (size (fun _ => True) k n y : ℝ) := by positivity
      nlinarith
    · have hc := CutProfileRows.cut_row (n := n) (k := k) (y := y) (m := n) (d := i)
        (by omega) hipos hl hu (200 * ((n : ℝ) + 1) * (Hi.choose i : ℝ)) (by positivity)
        (fun v hv => size_upper hipos (by omega) hv)
      rw [show 2 * n - n = n by omega, show k - i = j by omega] at hc
      exact hc
  have hsj : (size (fun _ => True) j n y : ℝ) ≤ 200 * ((n : ℝ) + 1) * (Hj.choose j : ℝ) :=
    size_upper hj1 (by omega) hy
  -- binomial comparison
  have hnR : (20 : ℝ) * k ≤ n := by exact_mod_cast hn
  have hA1 : (Hi : ℝ) ≤ ((n : ℝ) + 2 * k) / 3 := by
    have : 3 * Hi ≤ n + 2 * k := by omega
    have : (3 : ℝ) * Hi ≤ n + 2 * k := by exact_mod_cast this
    linarith
  have hA2 : (Hj : ℝ) ≤ ((n : ℝ) + 2 * k) / 3 := by
    have : 3 * Hj ≤ n + 2 * k := by omega
    have : (3 : ℝ) * Hj ≤ n + 2 * k := by exact_mod_cast this
    linarith
  have hBv0 : (0 : ℝ) < (2 * (n : ℝ) - 3 * k) / 3 := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    linarith
  have hBv : (2 * (n : ℝ) - 3 * k) / 3 ≤ ((Hk + 1 - (i + j) : ℕ) : ℝ) := by
    have h1 : 2 * n ≤ 3 * (Hk + 1 - (i + j)) + 3 * k := by omega
    have h2 : (2 : ℝ) * n ≤ 3 * ((Hk + 1 - (i + j) : ℕ) : ℝ) + 3 * k := by exact_mod_cast h1
    linarith
  have hcr := choose_ratio (a := Hi) (b := Hj) (c := Hk) (i := i) (j := j) hA1 hA2 hBv0 hBv
  rw [hj] at hcr
  have hratio : ((n : ℝ) + 2 * k) / 3 / ((2 * (n : ℝ) - 3 * k) / 3) ≤ 22 / 37 := by
    rw [div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0), div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpow : (((n : ℝ) + 2 * k) / 3 / ((2 * (n : ℝ) - 3 * k) / 3)) ^ k ≤ (22 / 37 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hratio k
  have hch := choose_half k i
  have hHk0 : (0 : ℝ) ≤ (Hk.choose k : ℝ) := by positivity
  have hprod : (Hi.choose i : ℝ) * (Hj.choose j : ℝ) ≤
      2 ^ i * (3 / 2 : ℝ) ^ k * (22 / 37 : ℝ) ^ k * (Hk.choose k : ℝ) := by
    calc (Hi.choose i : ℝ) * (Hj.choose j : ℝ)
        ≤ (k.choose i : ℝ) * (((n : ℝ) + 2 * k) / 3 / ((2 * (n : ℝ) - 3 * k) / 3)) ^ k *
            (Hk.choose k : ℝ) := hcr
      _ ≤ (2 ^ i * (3 / 2 : ℝ) ^ k) * (22 / 37 : ℝ) ^ k * (Hk.choose k : ℝ) := by
          gcongr
  have e33 : (3 / 2 : ℝ) ^ k * (22 / 37 : ℝ) ^ k = (33 / 37 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have hsz0 : (0 : ℝ) ≤ (size (fun _ => True) j n y : ℝ) := by positivity
  calc (((subjects n y).filter (fun x => K n x = i)).card : ℝ)
      ≤ (size (fun _ => True) j n y : ℝ) * (200 * ((n : ℝ) + 1) * (Hi.choose i : ℝ)) := hrow
    _ ≤ (200 * ((n : ℝ) + 1) * (Hj.choose j : ℝ)) * (200 * ((n : ℝ) + 1) * (Hi.choose i : ℝ)) :=
        mul_le_mul_of_nonneg_right hsj (by positivity)
    _ = 40000 * ((n : ℝ) + 1) ^ 2 * ((Hi.choose i : ℝ) * (Hj.choose j : ℝ)) := by ring
    _ ≤ 40000 * ((n : ℝ) + 1) ^ 2 * (2 ^ i * (3 / 2 : ℝ) ^ k * (22 / 37 : ℝ) ^ k * (Hk.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 40000 * ((n : ℝ) + 1) ^ 2 * 2 ^ i * (33 / 37 : ℝ) ^ k * (Hk.choose k : ℝ) := by
        rw [← e33]; ring
    _ ≤ 40000 * ((n : ℝ) + 1) ^ 2 * 2 ^ i * (33 / 37 : ℝ) ^ k * (100 * (subjects n y).card) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end CutProfileDecay

namespace CutProfileCrude
open FourthLift Finset CutProfileMain CutProfileDecay

theorem row_eq (n y i : ℕ) : row n y i = (subjects n y).filter (fun x => K n x = i) := rfl

theorem pow_cut (i : ℕ) : 2 ^ (3 * i / 2) ≤ 3 ^ i := by
  have h1 : (2 ^ (3 * i / 2)) ^ 2 ≤ (3 ^ i) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    calc 2 ^ (3 * i / 2 * 2) ≤ 2 ^ (3 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 ^ i := by rw [pow_mul]; norm_num
      _ ≤ 9 ^ i := Nat.pow_le_pow_left (by norm_num) i
      _ = 3 ^ (i * 2) := by rw [mul_comm, pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1

theorem label_bound {n k i y : ℕ} (u : ℕ) (hk : 2000 ≤ k) (h20 : k ≤ 20 * i) (hik : i ≤ k)
    (hn : 20 * k ≤ n) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) :
    (entries n y i u : ℝ) ≤
      20000 * ((n : ℝ) + 1) * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) * (subjects n y).card := by
  have hi100 : 100 ≤ i := by omega
  apply CutProfileTagged.tagged_general (k := k) (l := 3 * i / 2) (by omega) (by omega)
    (pow_cut i) hl hu _ (by positivity)
  intro w j z hw hij hjk hz
  exact ratio_general hi100 hij (by omega) hw hz

theorem K_le (n k y x : ℕ) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) (hx : x ∈ subjects n y) :
    K n x ≤ k := by
  rw [bandEq n k y hl hu, mem] at hx
  have hb := block n n x
  rw [show n + n = 2 * n by ring] at hb
  omega

theorem rows_sum (n k y : ℕ) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) :
    ∑ i ∈ range (k + 1), ((row n y i).card : ℝ) = (subjects n y).card := by
  have h := card_eq_sum_card_fiberwise (f := fun x => K n x) (s := subjects n y)
    (t := range (k + 1)) (fun x hx => by simp; have := K_le n k y x hl hu hx; omega)
  rw [h]; push_cast; apply sum_congr rfl; intro i _; rw [row_eq]

theorem geom_two (m : ℕ) : ∑ i ∈ range m, (2 : ℝ) ^ i ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]

theorem tiny_total (k : ℕ) :
    (∑ i ∈ range (k + 1), if 20 * i < k then (2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k else 0)
      ≤ 2 * (1 / 4 : ℝ) ^ (k / 20) := by
  have h1 : (∑ i ∈ range (k + 1), if 20 * i < k then (2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k else 0)
      ≤ ∑ i ∈ range (k / 20 + 1), (2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp at hi ⊢; omega
    · intro i _ _; positivity
  rw [← sum_mul] at h1
  have h2 := geom_two (k / 20 + 1)
  have h3 : (33 / 37 : ℝ) ^ k ≤ ((33 / 37 : ℝ) ^ 20) ^ (k / 20) := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4 : (2 : ℝ) * (33 / 37 : ℝ) ^ 20 ≤ 1 / 4 := by norm_num
  calc _ ≤ _ := h1
    _ ≤ 2 ^ (k / 20 + 1) * ((33 / 37 : ℝ) ^ 20) ^ (k / 20) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = 2 * ((2 : ℝ) * (33 / 37 : ℝ) ^ 20) ^ (k / 20) := by rw [pow_succ, mul_pow]; ring
    _ ≤ 2 * (1 / 4 : ℝ) ^ (k / 20) := by
        gcongr

theorem Pc_crude {n k y : ℕ} (hk : 2000 ≤ k) (hn : 20 * k ≤ n) (hl : 3 ^ k < y)
    (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    Pc n y ≤ 8000000 * ((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k / 20) +
      20000 * ((n : ℝ) + 1) * Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) := by
  set s : ℝ := ((subjects n y).card : ℝ) with hsdef
  have hs0 : 0 < s := by
    have := CutProfileNonempty.subjects_nonempty n k y (by omega) hl hu hy
    rw [hsdef]; exact_mod_cast this
  set D : ℝ := 20000 * ((n : ℝ) + 1) * Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) with hD
  have hD0 : 0 ≤ D := by positivity
  have hnR : (20 : ℝ) * k ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    linarith
  have hterm : ∀ i ∈ range (k + 1), energy n y i / s ^ 2 ≤
      (if 20 * i < k then 4000000 * ((n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k) else 0)
        + ((row n y i).card : ℝ) / s * D := by
    intro i hi
    have hik : i ≤ k := by simp at hi; omega
    have hrs := rowSq n y i
    have hrow0 : (0 : ℝ) ≤ ((row n y i).card : ℝ) := by positivity
    have hrowS : ((row n y i).card : ℝ) ≤ s := by
      rw [hsdef, row_eq]; exact_mod_cast card_filter_le _ _
    have hrD : 0 ≤ ((row n y i).card : ℝ) / s * D := by positivity
    by_cases h20 : 20 * i < k
    · rw [if_pos h20]
      have hE := hrs.2 ((row n y i).card) (fun u => by
        have : entries n y i u ≤ (row n y i).card := card_filter_le _ _
        exact_mod_cast this)
      have ht := tiny_row (n := n) (k := k) (i := i) (y := y) (by omega) (by omega) hn hl hu hy
      rw [← row_eq] at ht
      have : energy n y i / s ^ 2 ≤ ((row n y i).card : ℝ) / s := by
        rw [div_le_div_iff₀ (by positivity) hs0]
        nlinarith [mul_le_mul_of_nonneg_right hE hs0.le, mul_le_mul_of_nonneg_left hrowS hrow0]
      have h2 : ((row n y i).card : ℝ) / s ≤
          4000000 * ((n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k) := by
        rw [div_le_iff₀ hs0]
        calc ((row n y i).card : ℝ) ≤ _ := ht
          _ = _ := by ring
      linarith
    · rw [if_neg h20, zero_add]
      push_neg at h20
      have hlab : ∀ u, (entries n y i u : ℝ) ≤ D * s := by
        intro u
        have h1 := label_bound (n := n) (k := k) (i := i) (y := y) u hk h20 hik hn hl hu
        have hexp : Real.exp (-((i : ℝ) ^ 2 / (5 * n))) ≤ Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) := by
          apply Real.exp_le_exp.mpr; apply neg_le_neg
          have hki : (k : ℝ) ≤ 20 * i := by exact_mod_cast h20
          have hk0 : (0 : ℝ) ≤ k := by positivity
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (k : ℝ) ^ 2 ≤ 400 * (i : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hsq hnpos.le]
        calc (entries n y i u : ℝ) ≤ 20000 * ((n : ℝ) + 1) * Real.exp (-((i : ℝ) ^ 2 / (5 * n))) * s := h1
          _ ≤ 20000 * ((n : ℝ) + 1) * Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) * s := by gcongr
          _ = D * s := by rw [hD]
      have hE := hrs.2 (D * s) hlab
      rw [div_le_iff₀ (by positivity)]
      calc energy n y i ≤ ((row n y i).card : ℝ) * (D * s) := hE
        _ = ((row n y i).card : ℝ) / s * D * s ^ 2 := by field_simp
  rw [Pc_sum n k y hl hu]
  calc ∑ i ∈ range (k + 1), energy n y i / ((subjects n y).card : ℝ) ^ 2
      ≤ ∑ i ∈ range (k + 1), ((if 20 * i < k then 4000000 * ((n : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k) else 0) + ((row n y i).card : ℝ) / s * D) :=
        sum_le_sum hterm
    _ = 4000000 * ((n : ℝ) + 1) ^ 2 *
          (∑ i ∈ range (k + 1), if 20 * i < k then (2 : ℝ) ^ i * (33 / 37 : ℝ) ^ k else 0)
        + (∑ i ∈ range (k + 1), ((row n y i).card : ℝ)) / s * D := by
        rw [sum_add_distrib, mul_sum, sum_div, sum_mul]
        congr 1
        apply sum_congr rfl; intro i _; split_ifs <;> simp
    _ ≤ 4000000 * ((n : ℝ) + 1) ^ 2 * (2 * (1 / 4 : ℝ) ^ (k / 20)) + s / s * D := by
        rw [rows_sum n k y hl hu]
        gcongr
        exact tiny_total k
    _ = _ := by rw [div_self hs0.ne', hD]; ring

end CutProfileCrude

namespace CutProfileCrude
open FourthLift Finset CutProfileMain

theorem quarter_pow (m : ℕ) : (1 / 4 : ℝ) ^ m ≤ Real.exp (-(m : ℝ)) := by
  have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have h : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he
  calc (1 / 4 : ℝ) ^ m ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ (by norm_num) h m
    _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem crude_final {n k y : ℕ} (hk : 2000 ≤ k) (hn : 20 * k ≤ n) (hl : 3 ^ k < y)
    (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0)
    (hc : ((n : ℝ) + 1) ^ 6 ≤ Real.exp ((k : ℝ) ^ 2 / (4000 * n))) :
    Pc n y * Real.sqrt k ≤ 24020000 * ((k : ℝ) / n * Real.exp (-(1 / 8000) * (k : ℝ) ^ 2 / n)) := by
  have hP := Pc_crude hk hn hl hu hy
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnR : (20 : ℝ) * k ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set X : ℝ := (k : ℝ) ^ 2 / n with hX
  have hX0 : 0 ≤ X := by positivity
  have hXk : X ≤ k / 20 := by
    rw [hX, div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hsk : Real.sqrt k ≤ k := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsk0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  -- (n+1)^3 ≤ exp(X/8000)
  have hc3 : ((n : ℝ) + 1) ^ 3 ≤ Real.exp (X / 8000) := by
    have e : Real.exp ((k : ℝ) ^ 2 / (4000 * n)) = (Real.exp (X / 8000)) ^ 2 := by
      rw [← Real.exp_nat_mul, hX]; congr 1; field_simp; ring
    rw [e, show ((n : ℝ) + 1) ^ 6 = (((n : ℝ) + 1) ^ 3) ^ 2 by ring] at hc
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num : (2 : ℕ) ≠ 0)).mp hc
  have hE8 : Real.exp (-(1 / 8000) * (k : ℝ) ^ 2 / n) = Real.exp (-(X / 8000)) := by
    congr 1; rw [hX]; ring
  rw [hE8]
  -- target quantity T = (k/n) * exp(-X/8000)
  have hT : 0 < (k : ℝ) / n * Real.exp (-(X / 8000)) := by positivity
  -- key: (n+1)^2 * sqrt k ≤ (n+1)^3 * (k/n)
  have hkey : ((n : ℝ) + 1) * Real.sqrt k ≤ ((n : ℝ) + 1) ^ 2 * ((k : ℝ) / n) := by
    have : Real.sqrt k ≤ ((n : ℝ) + 1) * ((k : ℝ) / n) := by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) / n := by rw [le_div_iff₀ hnpos]; linarith
      calc Real.sqrt k ≤ k := hsk
        _ = 1 * k := by ring
        _ ≤ ((n : ℝ) + 1) / n * k := by gcongr
        _ = _ := by ring
    nlinarith
  -- term 2
  have ht2 : 20000 * ((n : ℝ) + 1) * Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) * Real.sqrt k ≤
      20000 * ((k : ℝ) / n * Real.exp (-(X / 8000))) := by
    have e2 : Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) = Real.exp (-(X / 8000)) * Real.exp (-(X / 8000)) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [hX]; field_simp; ring
    rw [e2]
    have hinv : ((n : ℝ) + 1) ^ 3 * Real.exp (-(X / 8000)) ^ 3 ≤ 1 := by
      rw [← mul_pow]
      have : ((n : ℝ) + 1) * Real.exp (-(X / 8000)) ≤ 1 := by
        have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
        have h2 : ((n : ℝ) + 1) ≤ Real.exp (X / 8000) := le_trans h1 hc3
        calc ((n : ℝ) + 1) * Real.exp (-(X / 8000)) ≤ Real.exp (X / 8000) * Real.exp (-(X / 8000)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      exact pow_le_one₀ (by positivity) this
    have hk' : ((n : ℝ) + 1) * Real.sqrt k ≤ ((n : ℝ) + 1) ^ 3 * ((k : ℝ) / n) := by
      have : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
      have hkn : 0 ≤ (k : ℝ) / n := by positivity
      nlinarith
    have hE0 : 0 ≤ Real.exp (-(X / 8000)) := (Real.exp_pos _).le
    have hE3 : 0 ≤ Real.exp (-(X / 8000)) ^ 3 := by positivity
    calc 20000 * ((n : ℝ) + 1) * (Real.exp (-(X / 8000)) * Real.exp (-(X / 8000)) ^ 3) * Real.sqrt k
        = 20000 * Real.exp (-(X / 8000)) * (Real.exp (-(X / 8000)) ^ 3 * (((n : ℝ) + 1) * Real.sqrt k)) := by ring
      _ ≤ 20000 * Real.exp (-(X / 8000)) * (Real.exp (-(X / 8000)) ^ 3 * (((n : ℝ) + 1) ^ 3 * ((k : ℝ) / n))) := by
          gcongr
      _ = 20000 * ((k : ℝ) / n) * Real.exp (-(X / 8000)) * (((n : ℝ) + 1) ^ 3 * Real.exp (-(X / 8000)) ^ 3) := by ring
      _ ≤ 20000 * ((k : ℝ) / n) * Real.exp (-(X / 8000)) * 1 := by gcongr
      _ = _ := by ring
  -- term 1
  have ht1 : 8000000 * ((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k / 20) * Real.sqrt k ≤
      24000000 * ((k : ℝ) / n * Real.exp (-(X / 8000))) := by
    have hq := quarter_pow (k / 20)
    have hm : (k : ℝ) / 20 - 1 ≤ ((k / 20 : ℕ) : ℝ) := by
      have : k ≤ 20 * (k / 20) + 19 := by omega
      have : (k : ℝ) ≤ 20 * ((k / 20 : ℕ) : ℝ) + 19 := by exact_mod_cast this
      linarith
    have hq2 : (1 / 4 : ℝ) ^ (k / 20) ≤ 3 * Real.exp (-(k : ℝ) / 20) := by
      calc (1 / 4 : ℝ) ^ (k / 20) ≤ Real.exp (-((k / 20 : ℕ) : ℝ)) := hq
        _ ≤ Real.exp (1 - (k : ℝ) / 20) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (-(k : ℝ) / 20) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 3 * Real.exp (-(k : ℝ) / 20) := by
            gcongr; linarith [Real.exp_one_lt_d9]
    -- (n+1)^3 * exp(-k/20) ≤ exp(-X/8000)
    have hb : ((n : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ) / 20) ≤ Real.exp (-(X / 8000)) := by
      calc ((n : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ) / 20) ≤ Real.exp (X / 8000) * Real.exp (-(k : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right hc3 (Real.exp_pos _).le
        _ = Real.exp (X / 8000 - (k : ℝ) / 20) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(X / 8000)) := Real.exp_le_exp.mpr (by linarith)
    have hk2 : ((n : ℝ) + 1) ^ 2 * Real.sqrt k ≤ ((n : ℝ) + 1) ^ 3 * ((k : ℝ) / n) := by
      have := hkey
      nlinarith
    have hq0 : 0 ≤ (1 / 4 : ℝ) ^ (k / 20) := by positivity
    have hkn : 0 ≤ (k : ℝ) / n := by positivity
    calc 8000000 * ((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k / 20) * Real.sqrt k
        = 8000000 * (1 / 4 : ℝ) ^ (k / 20) * (((n : ℝ) + 1) ^ 2 * Real.sqrt k) := by ring
      _ ≤ 8000000 * (3 * Real.exp (-(k : ℝ) / 20)) * (((n : ℝ) + 1) ^ 3 * ((k : ℝ) / n)) := by
          gcongr
      _ = 24000000 * ((k : ℝ) / n) * (((n : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ) / 20)) := by ring
      _ ≤ 24000000 * ((k : ℝ) / n) * Real.exp (-(X / 8000)) := by gcongr
      _ = _ := by ring
  calc Pc n y * Real.sqrt k
      ≤ (8000000 * ((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k / 20) +
          20000 * ((n : ℝ) + 1) * Real.exp (-((k : ℝ) ^ 2 / (2000 * n)))) * Real.sqrt k :=
        mul_le_mul_of_nonneg_right hP hsk0
    _ = 8000000 * ((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k / 20) * Real.sqrt k +
          20000 * ((n : ℝ) + 1) * Real.exp (-((k : ℝ) ^ 2 / (2000 * n))) * Real.sqrt k := by ring
    _ ≤ 24000000 * ((k : ℝ) / n * Real.exp (-(X / 8000))) + 20000 * ((k : ℝ) / n * Real.exp (-(X / 8000))) :=
        by linarith [ht1, ht2]
    _ = _ := by ring

end CutProfileCrude

namespace CutProfileMain
open FourthLift Finset

/-- What the middle band (guide Sections B and C) must supply. -/
def MidBand : Prop :=
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ K0 : ℕ, ∀ n k y : ℕ, K0 ≤ k → 0 < k → 20 * k ≤ n →
    n < 100 * k ^ 2 → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 →
    Pc n y * Real.sqrt k ≤ C₁ * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c₁ * (k : ℝ) ^ 2 / n))

theorem ga_bounds : 0 < CutProfile.ga ∧ CutProfile.ga < 1 := by
  obtain ⟨h3, h1, h2⟩ := CutProfile.sqrt3_facts
  unfold CutProfile.ga; constructor <;> linarith

theorem bound_of_mid (hm : MidBand) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k y : ℕ, 0 < k → 20 * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 →
      0 < (subjects n y).card ∧
      Pc n y * Real.sqrt k ≤ C * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) ∧
      (100 * k ^ 2 ≤ n → c * CutProfile.ga ^ k ≤ Pc n y * Real.sqrt k) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, K0, hmid⟩ := hm
  obtain ⟨hg0, hg1⟩ := ga_bounds
  set c := min (min c₁ (3 / 64)) 1 with hcdef
  have hc0 : 0 < c := by positivity
  have hcc₁ : c ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc64 : c ≤ 3 / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc1 : c ≤ 1 := min_le_right _ _
  set D := Real.sqrt K0 / CutProfile.ga ^ K0 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨c, C₁ + 288 + 94 + D, hc0, by positivity, ?_⟩
  intro n k y hk hn hl hu hy
  have hn3 : 3 * k ≤ n := by omega
  refine ⟨CutProfileNonempty.subjects_nonempty n k y hn3 hl hu hy, ?_, ?_⟩
  · have hnpos : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hkn : 0 ≤ (k : ℝ) / n := by positivity
    have hE0 : 0 ≤ Real.exp (-c * (k : ℝ) ^ 2 / n) := (Real.exp_pos _).le
    have hgk : 0 ≤ CutProfile.ga ^ k := by positivity
    have hT0 : 0 ≤ CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n) := by positivity
    rcases lt_or_ge k K0 with hkK | hkK
    · -- small k
      have h1 : Pc n y * Real.sqrt k ≤ Real.sqrt K0 := by
        have := Pc_le_one n y
        have hs : Real.sqrt k ≤ Real.sqrt K0 := Real.sqrt_le_sqrt (by exact_mod_cast hkK.le)
        have := Pc_nonneg n y
        nlinarith [Real.sqrt_nonneg (k : ℝ)]
      have h2 : Real.sqrt K0 ≤ D * CutProfile.ga ^ k := by
        have hgK : CutProfile.ga ^ K0 ≤ CutProfile.ga ^ k :=
          pow_le_pow_of_le_one hg0.le hg1.le hkK.le
        have hgK0 : 0 < CutProfile.ga ^ K0 := by positivity
        rw [hD, div_mul_eq_mul_div, le_div_iff₀ hgK0]
        exact mul_le_mul_of_nonneg_left hgK (Real.sqrt_nonneg _)
      have h3 : D * CutProfile.ga ^ k ≤ (C₁ + 288 + 94 + D) *
          (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
        have : D * CutProfile.ga ^ k ≤ D * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hD0
        nlinarith
      linarith
    rcases lt_or_ge n (100 * k ^ 2) with hnk | hnk
    · -- middle band
      have h1 := hmid n k y hkK hk hn hnk hl hu hy
      have hexp : Real.exp (-c₁ * (k : ℝ) ^ 2 / n) ≤ Real.exp (-c * (k : ℝ) ^ 2 / n) := by
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) ≤ (k : ℝ) ^ 2 / n := by positivity
        rw [neg_mul, neg_mul, neg_div, neg_div, mul_div_assoc, mul_div_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hcc₁ this)
      have h2 : C₁ * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c₁ * (k : ℝ) ^ 2 / n))
          ≤ C₁ * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
        apply mul_le_mul_of_nonneg_left _ hC₁.le
        nlinarith [mul_le_mul_of_nonneg_left hexp hkn]
      have h3 : C₁ * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n))
          ≤ (C₁ + 288 + 94 + D) * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
        apply mul_le_mul_of_nonneg_right _ hT0; linarith
      linarith
    · -- long range
      have h1 := long_upper n k y hk hnk hl hu hy
      have hx : c * (k : ℝ) ^ 2 / n ≤ 1 / 100 := by
        have hk2 : (100 : ℝ) * (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hnk
        rw [div_le_iff₀ hnpos]
        have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
        nlinarith
      have hexp : 1 / 2 ≤ Real.exp (-c * (k : ℝ) ^ 2 / n) := by
        have := Real.add_one_le_exp (-c * (k : ℝ) ^ 2 / n)
        have e : -c * (k : ℝ) ^ 2 / n = -(c * (k : ℝ) ^ 2 / n) := by ring
        rw [e] at this ⊢
        linarith
      have h2 : 144 * ((k : ℝ) / n) ≤ 288 * ((k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp hkn]
      have h3 : 94 * CutProfile.ga ^ k + 288 * ((k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n))
          ≤ (C₁ + 288 + 94 + D) * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
        have hX : 0 ≤ (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n) := by positivity
        nlinarith
      linarith
  · intro hnk
    have h1 := long_lower n k y hk hnk hl hu hy
    have : c * CutProfile.ga ^ k ≤ 3 / 64 * CutProfile.ga ^ k :=
      mul_le_mul_of_nonneg_right hc64 (by positivity)
    linarith

theorem R_rec (n x : ℕ) : R n x = Nat.rec (motive := fun _ => ℕ) x
    (fun _ y => if y % 2 = 0 then y / 2 else (3 * y + 1) / 2) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FourthLift.next, ih]; rfl

end CutProfileMain

open CutProfileMain in
theorem target_of_mid (hm : CutProfileMain.MidBand) : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let g : ℝ := (2 + Real.sqrt 3) / 6; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k y : ℕ, 0 < k → 20 * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 
    let P := (E : ℝ) / (S.card : ℝ)^2;
    0 < S.card ∧
    P * Real.sqrt k ≤ C * (g^k + (k : ℝ) / n * Real.exp (-c * (k : ℝ)^2 / n)) ∧
    (100 * k^2 ≤ n → c * g^k ≤ P * Real.sqrt k))) := by
  intro T U I K J g
  have hU : U = FourthLift.R := by
    funext n x; rw [R_rec]
  have hK : K = FourthLift.K := by
    funext n x
    show ((Finset.range n).filter (fun t => U t x % 2 = 1)).card = _
    rw [hU]; unfold FourthLift.K; rfl
  have hJ : J = FourthLift.tag := by
    funext n x
    show (K n x, U n (x % (2 ^ n))) = _
    rw [hK, hU]; unfold FourthLift.tag; rfl
  have hS : ∀ n y, (I (2 * n)).filter (fun x => U (2 * n) x = y) = FourthLift.subjects n y := by
    intro n y; rw [hU]; unfold FourthLift.subjects; rfl
  obtain ⟨c, C, hc, hC, hb⟩ := bound_of_mid hm
  refine ⟨c, C, hc, hC, ?_⟩
  intro n k y hk hn hl hu hy S E P
  have hSe : S = FourthLift.subjects n y := hS n y
  have hP : P = Pc n y := by
    show ((((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card : ℕ) : ℝ) / (S.card : ℝ) ^ 2 = _
    rw [hSe, hJ]; rfl
  have hg : g = CutProfile.ga := rfl
  rw [hP, hg, hSe]
  exact hb n k y hk hn hl hu hy

namespace CutProfileMain
open FourthLift

/-- RB4's announced interface: the sharp bound for n ≥ M k. -/
def SharpM : Prop :=
  ∃ M : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K0 : ℕ,
    ∀ n k y : ℕ, K0 ≤ k → M * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 →
      Pc n y * Real.sqrt k ≤ C * (CutProfileUpper.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n))

/-- below n = M k the crude band condition holds once k is large -/
theorem crude_cond (M : ℕ) : ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → 0 < n → n < M * k →
    ((n : ℝ) + 1) ^ 6 ≤ Real.exp ((k : ℝ) ^ 2 / (4000 * n)) := by
  set M' : ℝ := (M : ℝ) + 1 with hM'
  have hM'1 : 1 ≤ M' := by rw [hM']; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  set A : ℝ := 5040 * (4000 * M') ^ 7 * (2 * M') ^ 6 with hA
  refine ⟨⌈A⌉₊ + 1, ?_⟩
  intro n k hK hn hnk
  have hkA : A < k := by
    have := Nat.le_ceil A
    have : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hK
    push_cast at this; linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  have hk0 : (0 : ℝ) < k := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnM : (n : ℝ) ≤ M' * k := by
    have : (n : ℝ) < M * k := by exact_mod_cast hnk
    rw [hM']; nlinarith
  have hk1 : (1 : ℝ) ≤ k := by
    have ha1 : (1 : ℝ) ≤ 4000 * M' := by linarith
    have ha2 : (1 : ℝ) ≤ 2 * M' := by linarith
    have hb1 : (1 : ℝ) ≤ (4000 * M') ^ 7 := one_le_pow₀ ha1
    have hb2 : (1 : ℝ) ≤ (2 * M') ^ 6 := one_le_pow₀ ha2
    have : (1 : ℝ) ≤ A := by
      rw [hA]
      have : (1 : ℝ) ≤ (4000 * M') ^ 7 * (2 * M') ^ 6 := by nlinarith
      nlinarith
    linarith
  -- x = k/(4000 M') ≤ k^2/(4000 n)
  set x : ℝ := (k : ℝ) / (4000 * M') with hx
  have hxle : x ≤ (k : ℝ) ^ 2 / (4000 * n) := by
    rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp := Real.pow_div_factorial_le_exp x (by positivity) 7
  have hf : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hf] at hexp
  -- (n+1)^6 ≤ (2 M' k)^6 ≤ x^7/5040
  have hn1 : (n : ℝ) + 1 ≤ 2 * M' * k := by nlinarith
  have h6 : ((n : ℝ) + 1) ^ 6 ≤ (2 * M' * k) ^ 6 := pow_le_pow_left₀ (by positivity) hn1 6
  have h7 : (2 * M' * k) ^ 6 ≤ x ^ 7 / 5040 := by
    rw [hx, le_div_iff₀ (by norm_num), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have e : (2 * M' * k) ^ 6 * 5040 * (4000 * M') ^ 7 = A * (k : ℝ) ^ 6 := by rw [hA]; ring
    rw [e]
    have : A * (k : ℝ) ^ 6 ≤ (k : ℝ) * (k : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hkA.le (by positivity)
    calc A * (k : ℝ) ^ 6 ≤ (k : ℝ) * (k : ℝ) ^ 6 := this
      _ = (k : ℝ) ^ 7 := by ring
  calc ((n : ℝ) + 1) ^ 6 ≤ x ^ 7 / 5040 := le_trans h6 h7
    _ ≤ Real.exp x := hexp
    _ ≤ _ := Real.exp_le_exp.mpr hxle

theorem mid_of_sharpM (hs : SharpM) : MidBand := by
  obtain ⟨M, c₂, C₂, hc₂, hC₂, K2, hsh⟩ := hs
  obtain ⟨K3, hK3⟩ := crude_cond M
  refine ⟨min c₂ (1 / 8000), C₂ + 24020000, by positivity, by positivity, max (max K2 K3) 2000, ?_⟩
  intro n k y hK hk hn hnk hl hu hy
  have hkn : 0 ≤ (k : ℝ) / n := by positivity
  set c := min c₂ (1 / 8000) with hcdef
  have hexp : ∀ d : ℝ, c ≤ d → Real.exp (-d * (k : ℝ) ^ 2 / n) ≤ Real.exp (-c * (k : ℝ) ^ 2 / n) := by
    intro d hd
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 / n := by positivity
    rw [neg_mul, neg_mul, neg_div, neg_div, mul_div_assoc, mul_div_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hd this)
  have hT0 : 0 ≤ CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n) := by
    unfold CutProfile.ga; positivity
  rcases le_or_gt (M * k) n with hcase | hcase
  · have h1 := hsh n k y (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK) hcase hl hu hy
    rw [← ga_same] at h1
    have h2 := hexp c₂ (min_le_left _ _)
    calc Pc n y * Real.sqrt k ≤ _ := h1
      _ ≤ C₂ * (CutProfile.ga ^ k + (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
          apply mul_le_mul_of_nonneg_left _ hC₂.le
          have := mul_le_mul_of_nonneg_left h2 hkn
          linarith
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hT0; linarith
  · have hcond := hK3 n k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK) (by omega) hcase
    have h1 := CutProfileCrude.crude_final (le_trans (le_max_right _ _) hK) hn hl hu hy hcond
    have h2 := hexp (1 / 8000) (min_le_right _ _)
    calc Pc n y * Real.sqrt k ≤ _ := h1
      _ ≤ 24020000 * ((k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left h2 hkn
      _ ≤ _ := by
          have : 0 ≤ (k : ℝ) / n * Real.exp (-c * (k : ℝ) ^ 2 / n) := by positivity
          have : 0 ≤ CutProfile.ga ^ k := by unfold CutProfile.ga; positivity
          nlinarith

end CutProfileMain

