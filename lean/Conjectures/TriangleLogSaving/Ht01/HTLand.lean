import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTLiftSpec

open Finset
open scoped Classical

/-! Binary arithmetic of optional boundary positions. -/
namespace HT01.Lift

variable {A B a b k p z m n r s t : ℕ}

lemma split_bits (k a b : ℕ) :
    a &&& b = 0 ↔ (a / 2^k) &&& (b / 2^k) = 0 ∧
      (a % 2^k) &&& (b % 2^k) = 0 := by
  rw [← Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow]
  constructor
  · rintro h
    simp [h]
  · rintro ⟨h,h'⟩
    simpa [h,h'] using (Nat.mod_add_div (a &&& b) (2^k)).symm

lemma and_low (hp : p = 2^k) (ha : p ∣ A) (hb : p ∣ B)
    (hr : r < p) (hs : s < p) :
    (A+r) &&& (B+s) = 0 ↔ A &&& B = 0 ∧ r &&& s = 0 := by
  subst p
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  have h := Nat.two_pow_pos k
  rw [split_bits k, split_bits k (2^k*x), Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs, Nat.mul_add_div h, Nat.mul_add_div h,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs]
  simp [Nat.mul_div_cancel_left _ h]

lemma and_pair (hr : r < 2) (hs : s < 2) (a b : ℕ) :
    (2*a+r) &&& (2*b+s) = 0 ↔ a &&& b = 0 ∧ (r = 0 ∨ s = 0) := by
  rw [split_bits 1]
  simp only [pow_one, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt hs, add_zero]
  exact and_congr Iff.rfl (by interval_cases r <;> interval_cases s <;> decide)
lemma separated_complement (hp : p = 2^k) (hr : r < p)
    (he : r &&& (p-r) = 0) : r = 0 := by
  subst p
  induction k generalizing r with
  | zero => simpa using hr
  | succ k ih =>
    rw [pow_succ] at hr he
    obtain ⟨x, rfl | rfl⟩ : ∃ x, r = 2*x+0 ∨ r = 2*x+1 := ⟨r/2, by omega⟩
    · rw [show 2^k * 2 - (2*x+0) = 2*(2^k-x)+0 by omega,
        and_pair (by decide) (by decide)] at he
      have := ih (r := x) (by omega) he.1
      omega
    · rw [show 2^k * 2 - (2*x+1) = 2*(2^k-x-1)+1 by omega,
        and_pair (by decide) (by decide)] at he
      omega
theorem word_zero (n A : ℕ) : word n A 0 = onesWord n := by
  induction n generalizing A with
  | zero => simp [word, onesWord]
  | succ n ih =>
    simp only [word, lt_self_iff_false, false_and, ite_false, ih, onesWord, pow_succ]
    have := Nat.two_pow_pos n
    omega

def normal (A B : ℕ) : Prop :=
  (A &&& B = 0 ↔ A &&& (B-1) = 0 ∨ (A-1) &&& B = 0) ∧
    ¬(A &&& (B-1) = 0 ∧ (A-1) &&& B = 0)

def joint (A B : ℕ) : Prop :=
  ∃ k x y : ℕ, A = x+2^k ∧ B = y+2^k ∧ 2*2^k ∣ x ∧ 2*2^k ∣ y ∧ x &&& y = 0

lemma raise_even (he : a &&& b = 0) : 2*a &&& (2*b) = 0 := by
  simpa using (and_pair (r := 0) (s := 0) (by decide) (by decide) a b).mpr
    ⟨he, Or.inl rfl⟩

lemma binary_step (ha : 0 < A) (hb : 0 < B) : normal A B ∨ joint A B := by
  induction A using Nat.strong_induction_on generalizing B with
  | ind A ih =>
    have h0 : (0 : ℕ) < 2 := by decide
    have h1 : (1 : ℕ) < 2 := by decide
    obtain ⟨a,rfl|rfl⟩ : ∃ a, A = 2*a+0 ∨ A = 2*a+1 := ⟨A/2, by omega⟩ <;>
      obtain ⟨b,rfl|rfl⟩ : ∃ b, B = 2*b+0 ∨ B = 2*b+1 := ⟨B/2, by omega⟩
    · rcases ih a (by omega) (B := b) (by omega) (by omega) with hn|⟨k,x,y,hx,hy,h2,h3,hs⟩
      · left
        unfold normal at hn ⊢
        rw [show 2*a+0-1 = 2*(a-1)+1 by omega,
          show 2*b+0-1 = 2*(b-1)+1 by omega,
          and_pair h0 h0, and_pair h0 h1, and_pair h1 h0]
        simpa only [or_true, true_or, and_true] using hn
      · right
        refine ⟨k+1, 2*x, 2*y, ?_, ?_, ?_, ?_, raise_even hs⟩
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
        · rw [pow_succ']
          exact Nat.mul_dvd_mul_left _ h2
        · rw [pow_succ']
          exact Nat.mul_dvd_mul_left _ h3
    · left
      unfold normal
      rw [show 2*a+0-1 = 2*(a-1)+1 by omega, show 2*b+1-1 = 2*b+0 by omega,
        and_pair h0 h1, and_pair h0 h0, and_pair h1 h1]
      simp
    · left
      unfold normal
      rw [show 2*a+1-1 = 2*a+0 by omega, show 2*b+0-1 = 2*(b-1)+1 by omega,
        and_pair h1 h0, and_pair h1 h1, and_pair h0 h0]
      simp
    · by_cases hs : a &&& b = 0
      · exact Or.inr ⟨0,2*a,2*b,rfl,rfl,by simp,by simp,raise_even hs⟩
      · left
        unfold normal
        rw [show 2*a+1-1 = 2*a+0 by omega, show 2*b+1-1 = 2*b+0 by omega,
          and_pair h1 h1, and_pair h1 h0, and_pair h0 h1]
        simp [hs]

lemma word_zeros (n A B z : ℕ) (h : ∀ r < z, A &&& (B+r) = 0) :
    word (n+z) A (B+z) = 2^z * word n A B := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Nat.add_succ, Nat.add_succ, word, ite_eq_left ⟨by omega, by simpa using h z (by omega)⟩,
      Nat.succ_sub_one, ih (fun r hr => h r (by omega)), pow_succ', mul_assoc]

lemma power_and_low (hp : p = 2^k) (hr : r < p) : p &&& r = 0 := by
  subst p
  simp [Nat.two_pow_and, Nat.testBit_eq_false_of_lt hr]

theorem word_power {δ A B k : ℕ} (hd : δ ≤ A) (ha : A = 2^k) (hb : B < A) :
    word (A+B-δ) A B = 2^B * onesWord (A-δ) := by
  have h := word_zeros (A-δ) A 0 B (fun r hr => power_and_low ha (by omega))
  rw [zero_add, word_zero, show A-δ+B = A+B-δ by omega] at h
  exact h

theorem word_two {δ A : ℕ} (hd : δ ≤ A) (he : Even A) :
    word (A+2-δ) A 2 = 2^2 * onesWord (A-δ) := by
  have h : ∀ r < 2, A &&& (0+r) = 0 := by
    obtain ⟨a,ha⟩ := he
    rw [show A = 2*a+0 by omega]
    intro r hr
    change _ &&& (2*0+r) = 0
    rw [and_pair (by decide) hr]
    simp
  rw [show A+2-δ = A-δ+2 by omega]
  simpa only [zero_add,word_zero] using word_zeros (A-δ) A 0 2 h

lemma subtract_one_clash {q : ℕ} (hq : q = 2^k) (ha : q ∣ A) (hb : q ∣ B)
    (hp : 0 < B) (hr : 0 < r) (hl : r < q) : (A+r) &&& (B-1) ≠ 0 := by
  have h₀ : q ≤ B := Nat.le_of_dvd hp hb
  have h₁ : q ∣ B-q := Nat.dvd_sub hb (dvd_refl _)
  rw [show B-1 = B-q+(q-1) by omega]
  intro h
  have hu := ((and_low hq ha h₁ hl (by omega)).mp h).2
  subst q
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl] at hu
  omega

lemma subtract_clash {q : ℕ} (hq : q = 2^k) (ha : q ∣ A) (hb : q ∣ B)
    (hp : r ≤ B) (hr : 0 < r) (hl : r < q) : (A+r) &&& (B-r) ≠ 0 := by
  have h₀ : q ≤ B := Nat.le_of_dvd (by omega) hb
  have h₁ : q ∣ B-q := Nat.dvd_sub hb (dvd_refl _)
  rw [show B-r = B-q+(q-r) by omega]
  intro h
  have := separated_complement hq hl ((and_low hq ha h₁ hl (by omega)).mp h).2
  omega

lemma word_ones {q : ℕ} (hq : q = 2^k) (ha : q ∣ A) (hb : q ∣ B)
    (hr : r < q) (t : ℕ) :
    word (t+r) (A+r) B = 2^r * word t A B + onesWord r := by
  induction r with
  | zero => simp [onesWord]
  | succ r ih =>
    have h : ¬(0 < B ∧ (A+(r+1)) &&& (B-1) = 0) :=
      fun h => subtract_one_clash hq ha hb h.1 (by omega) hr h.2
    rw [Nat.add_succ, word, ite_eq_right h, show A+(r+1)-1 = A+r by omega,
      ih (by omega), onesWord, onesWord, pow_succ', mul_assoc]
    have := Nat.two_pow_pos r
    omega

theorem word_block {A₀ B₀ p z k t : ℕ} (hp : p = 2^k) (hz : z < p)
    (ha : 2*p ∣ A₀) (hb : 2*p ∣ B₀) (hs : A₀ &&& B₀ = 0) :
    word (t+(p+z)) (A₀+p) (B₀+z) =
      2^(p+z) * word t A₀ B₀ + 2^z * onesWord p := by
  have hu : 2*p = 2^(k+1) := by rw [pow_succ', hp]
  have h : ∀ r < z, (A₀+p) &&& (B₀+r) = 0 := by
    intro r hr
    exact (and_low hu ha hb (by omega) (by omega)).mpr ⟨hs, power_and_low hp (by omega)⟩
  rw [← add_assoc, word_zeros _ _ _ _ h, word_ones hu ha hb (by omega), mul_add,
    pow_add, mul_comm (2^p) (2^z), mul_assoc]

/-- Split off the lowest occupied bit of the first argument and the entire
shorter suffix of the second argument. The remaining high words stay disjoint. -/
lemma factor_low (ha : 0 < A) (hs : A &&& B = 0) :
    ∃ k x y z : ℕ, A = x+2^k ∧ B = y+z ∧ z < 2^k ∧
      2*2^k ∣ x ∧ 2*2^k ∣ y ∧ x &&& y = 0 := by
  induction A using Nat.strong_induction_on generalizing B with
  | ind A ih =>
    obtain ⟨b,s,rfl,hr⟩ : ∃ b s, B = 2*b+s ∧ s < 2 := ⟨B/2,B % 2,by omega,by omega⟩
    obtain ⟨a,rfl|rfl⟩ : ∃ a, A = 2*a+0 ∨ A = 2*a+1 := ⟨A/2, by omega⟩
    · rw [and_pair (by decide) hr] at hs
      obtain ⟨k,x,y,z,hx,hy,hz,h₂,h₃,he⟩ :=
        ih a (by omega) (by omega) hs.1
      refine ⟨k+1,2*x,2*y,2*z+s,?_,?_,?_,?_,?_,raise_even he⟩
      · rw [pow_succ']; omega
      · omega
      · rw [pow_succ']; omega
      · rw [pow_succ']
        exact Nat.mul_dvd_mul_left _ h₂
      · rw [pow_succ']
        exact Nat.mul_dvd_mul_left _ h₃
    · rw [and_pair (by decide) hr] at hs
      exact ⟨0,2*a,2*b,0,rfl,by omega,by decide,by simp,by simp,raise_even hs.1⟩

lemma multiple_gap {x y q : ℕ} (hx : q ∣ x) (hy : q ∣ y) (hlt : y < x) :
    y + q ≤ x := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hx hy)
  omega

lemma positive_gap {x y : ℕ} (ha : 2*p ∣ x) (hb : 2*p ∣ y)
    (hx : 0 < x) (hs : x &&& y = 0) (hne : y < x+p) :
    y + 2*p ≤ x := by
  rcases lt_trichotomy y x with h | rfl | h
  · exact multiple_gap ha hb h
  · rw [Nat.and_self] at hs
    omega
  · have := multiple_gap hb ha h
    omega

lemma same_high_clash (hp : p = 2^k) (ha : 2*p ∣ A) (hb : 2*p ∣ B) :
    (A+p) &&& (B+p) ≠ 0 := by
  have h0 : 0 < p := hp.symm ▸ Nat.two_pow_pos k
  have hq : 2*p = 2^(k+1) := by rw [pow_succ',hp]
  rw [ne_eq,and_low hq ha hb (by omega) (by omega), Nat.and_self]
  omega

lemma small_tail {x y : ℕ} (hp : p = 2^k) (ha : 2*p ∣ x)
    (hb : 2*p ∣ y) (hg : y+2*p ≤ x) (hx : 12 ≤ x+p) :
    12 ≤ x ∨ (x+p = 12 ∧ y+p = 4) := by
  have h0 : 0 < p := hp.symm ▸ Nat.two_pow_pos k
  by_cases h : 12 ≤ x
  · exact Or.inl h
  right
  have hlt : k < 3 := by
    by_contra! h'
    have h8 : 2^3 ≤ p := hp.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h'
    omega
  interval_cases k <;> subst p <;> norm_num at ha hb hg hx ⊢ <;> omega

lemma even_multiple (ha : 2*p ∣ A) : Even A :=
  even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ _) ha)

lemma even_subblock {x y : ℕ} (hx : 2*p ∣ x)
    (hy : 2*p ∣ y) (ha : Even (x+p)) (hb : Even (y+z)) (hz : z < p) :
    Even p ∧ Even z ∧ z+2 ≤ p := by
  have hp' : Even p := by
    obtain ⟨u, hu⟩ := even_multiple hx
    obtain ⟨v, hv⟩ := ha
    exact ⟨v-u,by omega⟩
  have hz' : Even z := by
    obtain ⟨u, hu⟩ := even_multiple hy
    obtain ⟨v, hv⟩ := hb
    exact ⟨v-u,by omega⟩
  refine ⟨hp', hz', ?_⟩
  obtain ⟨u, hu⟩ := hp'
  obtain ⟨v, hv⟩ := hz'
  omega

end HT01.Lift
