import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.ExtendedSquarefreeTypeII
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.ConcreteCorrelationAndEnergy
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIExponentBalance
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIRowLift

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes
namespace FareyGram

open Matrix Finset
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped MatrixGroups Classical ComplexConjugate

structure Normal (s : SL2Z) : Prop where
  c : 0 < s 1 0
  d : 0 < s 1 1
  a : 0 < s 0 0
  ac : s 0 0 ≤ s 1 0
  b : 0 ≤ s 0 1
  bd : s 0 1 < s 1 1

def top (s : SL2Z) := s 0 0 + s 0 1

def bot (s : SL2Z) := s 1 0 + s 1 1

theorem normal_row {u : ℕ} {r : Fin u} {s : SL2Z} (h : typeIIRow u r s) :
    Normal s := by
  obtain ⟨hc, hd, hs, hr⟩ := h
  have ht := pair_det s
  have hp : 0 ≤ s 0 0 * s 1 0 + s 0 1 * s 1 1 := by omega
  have hq : s 0 0 * s 1 0 + s 0 1 * s 1 1 < s 1 0 ^ 2 + s 1 1 ^ 2 := by omega
  have ha : 0 < s 0 0 := by
    by_contra! hn
    have : s 0 1 < 0 := by nlinarith
    nlinarith
  have hb : 0 ≤ s 0 1 := by
    by_contra! hn
    nlinarith [show 1 ≤ s 0 0 by omega, show 1 ≤ s 1 1 by omega]
  have hbd : s 0 1 < s 1 1 := by
    by_contra! hn
    have : s 1 0 < s 0 0 := by
      by_contra! he
      nlinarith
    nlinarith
  have hac : s 0 0 ≤ s 1 0 := by
    by_contra! hn
    nlinarith [show s 1 0 + 1 ≤ s 0 0 by omega,
      show s 0 1 + 1 ≤ s 1 1 by omega]
  exact ⟨hc, hd, ha, hac, hb, hbd⟩

private theorem primitive_eq {a b c d x y z w : ℤ}
    (hb : 0 < b) (hd : 0 < d) (h : x * a - y * b = 1)
    (k : z * c - w * d = 1) (e : a * d = c * b) : a = c ∧ b = d := by
  have h₁ : b ∣ d := by
    refine ⟨x * c - y * d, ?_⟩
    linear_combination x * e - d * h
  have h₂ : d ∣ b := by
    refine ⟨z * a - w * b, ?_⟩
    linear_combination -z * e - b * k
  have he := le_antisymm (Int.le_of_dvd hd h₁) (Int.le_of_dvd hb h₂)
  subst d
  exact ⟨mul_right_cancel₀ hb.ne' e, rfl⟩

theorem bottom_inj {s t : SL2Z} (hs : Normal s) (ht : Normal t)
    (e : s 1 0 * t 1 1 = t 1 0 * s 1 1) : s = t := by
  obtain ⟨hd, hc⟩ := primitive_eq hs.c ht.c (pair_det s) (pair_det t) (by linarith)
  have h := pair_det t
  rw [← hc, ← hd] at h
  obtain ⟨ha, hb⟩ := farey_numerator_unique hs.c hs.d (pair_det s) h
    hs.a hs.ac ht.a (ht.ac.trans_eq hc.symm)
  exact entries_inj (by simp only [entries, ha, hb, hc, hd])

private theorem col_det (s : SL2Z) :
    s 1 1 * top s - s 0 1 * bot s = 1 := by
  unfold top bot
  linear_combination pair_det s

theorem col_inj {s t : SL2Z} (hs : Normal s) (ht : Normal t)
    (e : top s * bot t = top t * bot s) : s = t := by
  have bp (g : SL2Z) (h : Normal g) : 0 < bot g := add_pos h.c h.d
  obtain ⟨ha, hb⟩ := primitive_eq (bp s hs) (bp t ht) (col_det s) (col_det t) e
  have h := col_det t
  rw [← ha, ← hb] at h
  obtain ⟨hd, _⟩ := farey_numerator_unique (bp s hs)
    (add_pos_of_pos_of_nonneg hs.a hs.b) (col_det s) h hs.d
    (le_add_of_nonneg_left hs.c.le) ht.d
    ((le_add_of_nonneg_left ht.c.le).trans_eq hb.symm)
  unfold bot at hb
  exact bottom_inj hs ht (by rw [hd, show s 1 0 = t 1 0 by omega])

def rel {S : Finset SL2Z} (i j : ↥S) := i.val * j.val⁻¹

def fiber (S : Finset SL2Z) (g : SL2Z) :=
  (univ : Finset (↥S × ↥S)).filter fun p => rel p.1 p.2 = g

theorem recover {S : Finset SL2Z} {g : SL2Z} {p : ↥S × ↥S}
    (h : p ∈ fiber S g) : p.1.val = g * p.2.val := by
  rw [← (mem_filter.mp h).2, rel, inv_mul_cancel_right]

private theorem separated {ι : Type} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |f i - f j|) :
    (s.card : ℝ) ≤ B + 1 := by
  have h : s.card ≤ (range (⌊B⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun i => ⌊f i⌋₊)
    · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hf i hi).2))
    · intro i hi j hj he
      by_contra hn
      have h₀ := Nat.floor_le (hf i hi).1
      have h₁ := Nat.lt_floor_add_one (f i)
      dsimp only at he
      rw [he] at h₀ h₁
      exact (not_lt_of_ge (hs i hi j hj hn)) (abs_lt.mpr (by
        constructor <;> linarith [Nat.floor_le (hf j hj).1, Nat.lt_floor_add_one (f j)]))
  rw [card_range] at h
  exact (Nat.cast_le.mpr h : (s.card : ℝ) ≤ ↑(⌊B⌋₊ + 1)).trans
    (by push_cast; linarith [Nat.floor_le hB])

theorem multiplicity (S : Finset SL2Z) (g : SL2Z) {R : ℝ} (hr : 0 < R)
    (hn : ∀ i : ↥S, Normal i.val) (hb : ∀ i : ↥S, (bot i.val : ℝ) ≤ R)
    (hc : g 1 0 ≠ 0) :
    ((fiber S g).card : ℝ) ≤ 4 * R ^ 2 / |(g 1 0 : ℝ)| + 1 := by
  let X (p : ↥S × ↥S) : ℝ := bot p.2.val
  let Y (p : ↥S × ↥S) : ℝ := bot p.1.val
  let Z (p : ↥S × ↥S) := X p + Y p
  let B := 4 * R ^ 2 / |(g 1 0 : ℝ)|
  have cp : 0 < |(g 1 0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have bp (i : ↥S) : 0 < (bot i.val : ℝ) := by
    exact_mod_cast add_pos (hn i).c (hn i).d
  have zp (p) : 0 < Z p := add_pos (bp _) (bp _)
  have zu (p) : Z p ≤ 2 * R := by
    unfold Z X Y
    linarith [hb p.1, hb p.2]
  have hz : 0 ≤ B := by unfold B; positivity
  apply separated _ (fun p => B * X p / Z p) hz
  · intro p _
    exact ⟨div_nonneg (mul_nonneg hz (bp _).le) (zp p).le,
      (div_le_iff₀ (zp p)).mpr (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (bp _).le) hz)⟩
  intro p hp q hq hpq
  have hdet : top p.2.val * bot q.2.val - top q.2.val * bot p.2.val ≠ 0 := by
    intro he
    have h := col_inj (hn p.2) (hn q.2) (sub_eq_zero.mp he)
    exact hpq (Prod.ext (Subtype.ext (by rw [recover hp, recover hq, h]))
      (Subtype.ext h))
  have lin (v : ↥S × ↥S) (hv : v ∈ fiber S g) :
      Y v = (g 1 0 : ℝ) * top v.2.val + (g 1 1 : ℝ) * X v := by
    unfold X Y
    rw [recover hv]
    have hm : bot (g * v.2.val) = g 1 0 * top v.2.val + g 1 1 * bot v.2.val := by
      unfold bot top
      change ((g * v.2.val : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
          ((g * v.2.val : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = _
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    exact_mod_cast hm
  have gap : |(g 1 0 : ℝ)| ≤ |X p * Z q - X q * Z p| := by
    have he : X p * Z q - X q * Z p = -(g 1 0 : ℝ) *
        ((↑(top p.2.val * bot q.2.val - top q.2.val * bot p.2.val) : ℝ)) := by
      unfold Z
      rw [lin p hp, lin q hq]
      unfold X
      push_cast
      ring
    rw [he, abs_mul, abs_neg]
    apply le_mul_of_one_le_right (abs_nonneg _)
    have h : 1 ≤ |top p.2.val * bot q.2.val - top q.2.val * bot p.2.val| :=
      Int.one_le_abs hdet
    exact_mod_cast h
  rw [div_sub_div _ _ (zp p).ne' (zp q).ne',
    show B * X p * Z q - Z p * (B * X q) = B * (X p * Z q - X q * Z p) by ring,
    abs_div, abs_mul, abs_of_nonneg hz, abs_of_pos (mul_pos (zp p) (zp q)),
    le_div_iff₀ (mul_pos (zp p) (zp q)), one_mul]
  calc
    _ ≤ 2 * R * (2 * R) := mul_le_mul (zu p) (zu q) (zp q).le (by positivity)
    _ = B * |(g 1 0 : ℝ)| := by
      unfold B
      rw [div_mul_cancel₀ _ cp.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap hz

structure Cone (L : ℕ) (t : SL2Z) : Prop where
  a : 0 < t 0 0
  b : 0 ≤ t 0 1
  c : 0 ≤ t 1 0
  d : 0 < t 1 1
  u : top t ≤ L
  v : bot t ≤ L

theorem product_bot (s t : SL2Z) :
    bot (s * t) = s 1 0 * top t + s 1 1 * bot t := by
  unfold bot top
  change ((s * t : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
      ((s * t : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = _
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem mul_entry (s t : SL2Z) (i j : Fin 2) :
    (s * t) i j = s i 0 * t 0 j + s i 1 * t 1 j := by
  change ((s * t : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem factor (L : ℕ) (hL : 1 ≤ L) (g : SL2Z) (hg : Normal g)
    (hbig : 2 * (L : ℤ) < bot g) :
    ∃ s t : SL2Z, g = s * t ∧ Normal s ∧ Cone L t ∧ (L : ℤ) < top t + bot t := by
  let u : SL2Z := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩
  let v : SL2Z := ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩
  suffices ∀ n : ℕ, ∀ s t : SL2Z, bot s ≤ (n : ℤ) → g = s * t → Normal s →
      Cone L t → ∃ i j : SL2Z, g = i * j ∧ Normal i ∧ Cone L j ∧
        (L : ℤ) < top j + bot j by
    exact this (bot g).toNat g 1 (by omega) (mul_one g).symm hg
      (by constructor <;> simp [top, bot, hL])
  intro n
  induction n with
  | zero =>
    intro s t hn _ hs _
    have := add_pos hs.c hs.d
    unfold bot at hn
    omega
  | succ n ih =>
    intro s t hn he hs ht
    by_cases h : (L : ℤ) < top t + bot t
    · exact ⟨s, t, he, hs, ht, h⟩
    obtain ⟨hc, hd, ha, hac, hb, hbd⟩ := hs
    obtain ⟨ha', hb', hc', hd', hu, hv⟩ := ht
    unfold bot at hn
    unfold top at h hu
    unfold bot at h hv
    have det := pair_det s
    rcases lt_trichotomy (s 1 0) (s 1 1) with hl | hl | hl
    · let z : SL2Z := ⟨!![s 0 0, s 0 1 - s 0 0; s 1 0, s 1 1 - s 1 0],
        by rw [Matrix.det_fin_two_of]; linear_combination det⟩
      have hz : z * u = s := by
        apply entries_inj
        simp only [entries, mul_entry]
        simp [z, u]
      refine ih z (u * t) ?_ (by rw [← mul_assoc, hz, ← he]) ?_ ?_
      · change s 1 0 + (s 1 1 - s 1 0) ≤ (n : ℤ)
        omega
      · have h₁ : s 0 0 ≤ s 0 1 := by
          by_contra! hne
          nlinarith [show s 0 1 + 1 ≤ s 0 0 by omega, show 1 ≤ s 1 0 by omega]
        have h₂ : s 0 1 - s 0 0 < s 1 1 - s 1 0 := by
          by_contra! hne
          nlinarith [mul_le_mul_of_nonneg_right hac (sub_nonneg.mpr hl.le),
            mul_le_mul_of_nonneg_right hne hc.le]
        exact ⟨hc, sub_pos.mpr hl, ha, hac, sub_nonneg.mpr h₁, h₂⟩
      · constructor <;> (simp only [top, bot, mul_entry]; simp [u]; omega)
    · have hc1 : s 1 0 = 1 := by
        rw [← hl] at det
        have hdv : s 1 0 ∣ 1 := ⟨s 0 0 - s 0 1, by linear_combination -det⟩
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdv
        omega
      rw [he, product_bot, ← hl, hc1, one_mul, one_mul] at hbig
      unfold top bot at hbig
      omega
    · let z : SL2Z := ⟨!![s 0 0 - s 0 1, s 0 1; s 1 0 - s 1 1, s 1 1],
        by rw [Matrix.det_fin_two_of]; linear_combination det⟩
      have hz : z * v = s := by
        apply entries_inj
        simp only [entries, mul_entry]
        simp [z, v]
      refine ih z (v * t) ?_ (by rw [← mul_assoc, hz, ← he]) ?_ ?_
      · change s 1 0 - s 1 1 + s 1 1 ≤ (n : ℤ)
        omega
      · have h₁ : s 0 1 < s 0 0 := by
          by_contra! hne
          nlinarith
        have h₂ : s 0 0 - s 0 1 ≤ s 1 0 - s 1 1 := by
          by_contra! hne
          nlinarith [mul_le_mul_of_nonneg_right (show s 0 1 + 1 ≤ s 1 1 by omega)
            (sub_nonneg.mpr hl.le), mul_le_mul_of_nonneg_right
              (show s 1 0 - s 1 1 + 1 ≤ s 0 0 - s 0 1 by omega) hd.le,
              show 1 ≤ s 1 1 by omega]
        exact ⟨sub_pos.mpr hl, hd, sub_pos.mpr h₁, h₂, hb, hbd⟩
      · constructor <;> (simp only [top, bot, mul_entry]; simp [v]; omega)

theorem cone_inj {L : ℕ} {s t : SL2Z} (hs : Cone L s) (ht : Cone L t)
    (h : top s = top t) (k : bot s = bot t) : s = t := by
  have d (g : SL2Z) : g 0 0 * bot g - g 1 0 * top g = 1 := by
    unfold bot top
    linear_combination pair_det g
  have e := d t
  rw [← h, ← k] at e
  obtain ⟨ha, hc⟩ := farey_numerator_unique (add_pos_of_pos_of_nonneg hs.a hs.b)
    (add_pos_of_nonneg_of_pos hs.c hs.d) (d s) e hs.a (le_add_of_nonneg_right hs.b)
    ht.a ((le_add_of_nonneg_right ht.b).trans_eq h.symm)
  unfold top at h
  unfold bot at k
  apply entries_inj
  simp only [entries, Prod.mk.injEq]
  omega

theorem rect {ι : Type} (S : Finset ι) (u v : ι → ℤ) (b : ι → Bool)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : ∀ i ∈ S, 0 < u i ∧ (u i : ℝ) ≤ A ∧ 0 < v i ∧ (v i : ℝ) ≤ B)
    (hi : ∀ i ∈ S, ∀ j ∈ S, u i = u j → v i = v j → b i = b j → i = j) :
    (S.card : ℝ) ≤ 2 * A * B := by
  have h : S.card ≤ ((univ : Finset Bool) ×ˢ Icc 1 ⌊A⌋₊ ×ˢ Icc 1 ⌊B⌋₊).card := by
    apply card_le_card_of_injOn (fun i => (b i, (u i).toNat, (v i).toNat))
    · intro i h
      obtain ⟨hp, hx, hq, hy⟩ := hm i h
      rw [Finset.mem_coe, mem_product, mem_product]
      simp only [mem_univ, true_and, mem_Icc]
      exact ⟨⟨by omega, Nat.le_floor (by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
        exact hx)⟩, by omega, Nat.le_floor (by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hq.le]
          exact hy)⟩
    · intro i h j k e
      simp only [Prod.mk.injEq] at e
      have := hm i h
      have := hm j k
      exact hi i h j k (by omega) (by omega) e.1
  simp [card_product, Nat.card_Icc] at h
  calc
    _ ≤ 2 * ((⌊A⌋₊ : ℝ) * ⌊B⌋₊) := by exact_mod_cast h
    _ ≤ 2 * (A * B) := by gcongr <;> apply Nat.floor_le <;> assumption
    _ = _ := by ring

local instance tupleFin (q : ℕ) : Fintype (ProjectiveTuple q) := by
  letI (p : PairPrime q) : NeZero p.val := ⟨(pairPrime_prime p).ne_zero⟩
  unfold ProjectiveTuple ProjLine
  infer_instance

def act {q : ℕ} (g : SL2Z) (z : ProjectiveTuple q) : ProjectiveTuple q :=
  fun p => pairLineAct p.val g (z p)

theorem compose {q : ℕ} (g h : SL2Z) (z : ProjectiveTuple q) :
    act g (act h z) = act (g * h) z := by
  funext p
  letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
  exact (pairLineAct_mul p.val g h (z p)).symm

@[simp] theorem unit_act {q : ℕ} (z : ProjectiveTuple q) : act 1 z = z := by
  funext p
  letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
  simpa [act, pairLineAct, Matrix.one_apply] using sl2ActP_one p.val (z p)

def perm (q : ℕ) (g : SL2Z) : Equiv.Perm (ProjectiveTuple q) where
  toFun := act g
  invFun := act g⁻¹
  left_inv z := by rw [compose, inv_mul_cancel, unit_act]
  right_inv z := by rw [compose, mul_inv_cancel, unit_act]

def roots (q : ℕ) := (univ : Finset (ProjectiveTuple q)).filter fun z =>
  ∀ p, ∃ x : ZMod p.val, z p = some x ∧ x ^ 2 = -1

def aff (a : SqMod) (x : ZMod a.val) : ProjectiveTuple a.val :=
  fun p => some (x.val : ZMod p.val)

variable (P : CorrelationFamily)

def win (a : SqMod) (y : ProjectiveTuple a.val) : ℝ :=
  ∑ x : ZMod a.val, if y = aff a x then P.F a x else 0

def linear (g : SL2Z) : ℂ :=
  ∑ a ∈ P.mods, P.β a.val * ∑ z ∈ roots a.val, (win P a (act g z) : ℂ)

abbrev Index := Σ a : ↥P.mods, ProjectiveTuple a.val.val

def sample {q : ℕ} (t : SL2Z) (y : ProjectiveTuple q) : ℂ :=
  if act t⁻¹ y ∈ roots q then 1 else 0

def D (S : Finset SL2Z) : Matrix (↥S) (Index P) ℂ :=
  Matrix.of fun i k => P.β k.1.val.val * win P k.1.val (act i.val k.2)

def E (T : Finset SL2Z) : Matrix (Index P) (↥T) ℂ :=
  Matrix.of fun k j => sample j.val k.2

theorem sample_sum {q : ℕ} (t : SL2Z) (f : ProjectiveTuple q → ℂ) :
    (∑ y, f y * sample t y) = ∑ z ∈ roots q, f (act t z) := by
  rw [← Equiv.sum_comp (perm q t) (fun y => f y * sample t y)]
  simp only [perm, Equiv.coe_fn_mk, sample, compose, inv_mul_cancel, unit_act,
    mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem product (S T : Finset SL2Z) (i : ↥S) (j : ↥T) :
    (D P S * E P T) i j = linear P (i.val * j.val) := by
  rw [Matrix.mul_apply, linear, ← Finset.sum_attach P.mods]
  try unfold Index
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  simp only [D, E, Matrix.of_apply]
  rw [sample_sum]
  simp only [compose, mul_sum]

theorem corr_identity (a : SqMod) (s t : SL2Z) :
    (∑ y : ProjectiveTuple a.val, win P a (act s y) * win P a (act t y)) =
      a.form (s * t⁻¹) (P.F a) := by
  rw [← Equiv.sum_comp (perm a.val t⁻¹)
    (fun y => win P a (act s y) * win P a (act t y))]
  simp only [perm, Equiv.coe_fn_mk, compose, mul_inv_cancel, unit_act]
  conv_lhs =>
    arg 2
    ext y
    rw [mul_comm, win, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq']
  rw [win, mul_sum]
  apply sum_congr rfl
  intro y _
  have he : act (s * t⁻¹) (aff a x) = aff a y ↔ a.moves (s * t⁻¹) x y :=
    ⟨fun h p => congrFun h p, fun h => funext h⟩
  by_cases h : a.moves (s * t⁻¹) x y <;> simp [he, SqMod.gate, h, mul_comm]

theorem gram (S : Finset SL2Z) (i j : ↥S) :
    (D P S * (D P S)ᴴ) i j = (((P.Q : ℝ) ^ 2 : ℝ) : ℂ) * P.corr (rel i j) := by
  rw [Matrix.mul_apply, CorrelationFamily.corr, Complex.ofReal_sum, mul_sum,
    ← Finset.sum_attach P.mods]
  try unfold Index
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  rw [rel, ← corr_identity, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro y _
  have hq := P.Qpos.ne'
  have hs : (P.Q : ℝ) ^ 2 * P.scale a.val ^ 2 = ‖P.β a.val.val‖ ^ 2 := by
    unfold CorrelationFamily.scale
    field_simp
  simp only [D, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [← mul_assoc _ (↑(P.scale a.val ^ 2) : ℂ), ← Complex.ofReal_mul, hs,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

def disc (g : SL2Z) := rotDisc (g 0 0) (g 0 1) (g 1 0) (g 1 1)

theorem collision (a : SqMod) (g : SL2Z) {z : ProjectiveTuple a.val}
    (hz : z ∈ roots a.val) (hy : act g z ∈ roots a.val) :
    a.val ∣ (disc g).natAbs := by
  rw [← Int.natCast_dvd]
  apply squarefree_dvd_rotDisc (Nat.pos_of_ne_zero a.property.ne_zero) a.property (pair_det g)
  intro p hp hd
  let i : PairPrime a.val := ⟨p, (Nat.mem_primeFactors_of_ne_zero a.property.ne_zero).mpr
    ⟨hp,hd⟩⟩
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx, hx'⟩ := (mem_filter.mp hz).2 i
  obtain ⟨y, hy, hy'⟩ := (mem_filter.mp hy).2 i
  change pairLineAct p g (z i) = some y at hy
  rw [hx] at hy
  refine ⟨y.val, 1, x.val, 1, ?_⟩
  change (x : ZMod p) ^ 2 = -1 at hx'
  change (y : ZMod p) ^ 2 = -1 at hy'
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_zmod_val, one_pow, hx', hy', neg_add_cancel,
    one_ne_zero, and_false, not_false_eq_true, true_and, mul_one]
  simp only [pairLineAct, sl2ActP] at hy
  split_ifs at hy with hn
  rw [sub_eq_zero, ← Option.some.inj hy, mul_comm (_ + _) (_ * _⁻¹), mul_assoc,
    inv_mul_cancel₀ hn, mul_one]

theorem gram_entry (T : Finset SL2Z) (i j : ↥T) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ a ∈ P.mods, ((roots a.val).card : ℝ) ≤ B) :
    ‖((E P T)ᴴ * E P T) i j‖ ≤
      if disc (i.val⁻¹ * j.val) = 0 then 2 * P.Q * B
      else ((disc (i.val⁻¹ * j.val)).natAbs.divisors.card : ℝ) * B := by
  let g := i.val⁻¹ * j.val
  let A := P.mods.filter fun a => a.val ∣ (disc g).natAbs
  have h : ‖((E P T)ᴴ * E P T) i j‖ ≤ (A.card : ℝ) * B := by
    rw [Matrix.mul_apply]
    try unfold Index
    rw [Fintype.sum_sigma]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const, show A = P.mods.filter
      (fun a => a.val ∣ (disc g).natAbs) from rfl, sum_filter, ← Finset.sum_attach P.mods]
    apply sum_le_sum
    intro a ha
    simp only [E, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [sample_sum]
    split_ifs with hd
    · refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun z _ => ?_).trans ?_
      · unfold sample
        split <;> simp
      · simpa using hr a.val a.property
    · have h0 (z) (hz : z ∈ roots a.val.val) : act (i.val⁻¹ * j.val) z ∉ roots a.val.val :=
        fun he => hd (collision a.val g hz he)
      rw [sum_eq_zero (fun z hz => by
        simp only [sample, compose, if_neg (h0 z hz), star_zero]), norm_zero]
  split_ifs with he
  · exact h.trans (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show A.card ≤ 2 * P.Q from (card_filter_le _ _).trans P.mod_card)) hb)
  · refine h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hb)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    exact fun a ha => Nat.mem_divisors.mpr
      ⟨(mem_filter.mp ha).2, Int.natAbs_ne_zero.mpr he⟩

theorem four {ι : Type} [Fintype ι] (u : ι → SL2Z) (hi : Function.Injective u)
    (f : ι → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, ‖f i‖ ≤ if disc (u i) = 0 then B else 0) :
    (∑ i, ‖f i‖) ≤ 4 * B := by
  let S := univ.filter fun i => disc (u i) = 0
  let T : Finset (ℤ × ℤ × ℤ × ℤ) :=
    {(1,0,0,1),(-1,0,0,-1),(0,-1,1,0),(0,1,-1,0)}
  have hs : S.card ≤ 4 := by
    refine (card_le_card_of_injOn (entries ∘ u) (t := T) ?_
      (entries_inj.comp hi).injOn).trans (by decide)
    intro i hi
    have h₁ := (rotDisc_eq_zero_iff (pair_det (u i))).mp (mem_filter.mp hi).2
    rw [Finset.mem_coe]
    simpa only [T, mem_insert, mem_singleton, Function.comp_apply, entries,
      Prod.mk.injEq] using h₁
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb

theorem corr_le (g : SL2Z) : |P.corr g| ≤ P.plus g := by
  unfold CorrelationFamily.corr CorrelationFamily.plus
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold SqMod.form
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (a.gate_nn g x y)]

theorem normD (S : Finset SL2Z) :
    frobSq (D P S) ≤ (S.card : ℝ) * ((P.Q : ℝ) ^ 2 * (P.rare * P.H)) := by
  have hc : (S.card : ℝ) = ∑ _ : ↥S, (1 : ℝ) := by simp
  rw [hc, sum_mul, frobSq]
  apply sum_le_sum
  intro i _
  have hh := gram P S i i
  rw [Matrix.mul_apply, rel, mul_inv_cancel] at hh
  have he := congrArg Complex.re hh
  simp only [Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul] at he
  rw [he, one_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((corr_le P 1).trans (P.plus_le 1))) (sq_nonneg _)

theorem split_bound (S T : Finset SL2Z) {B V A : ℝ}
    (hb : 0 ≤ B) (hv : 0 ≤ V) (ha : 0 ≤ A)
    (hr : ∀ a ∈ P.mods, ((roots a.val).card : ℝ) ≤ B)
    (hd : ∀ i j : ↥T, ((disc (i.val⁻¹ * j.val)).natAbs.divisors.card : ℝ) ≤ V)
    (hg : frobSq (D P S * (D P S)ᴴ) ≤ (P.Q : ℝ) ^ 4 * A) :
    frobSq (D P S * E P T) ≤ 4 * (2 * P.Q * B) * frobSq (D P S) +
      T.card * (V * B) * (P.Q : ℝ) ^ 2 * Real.sqrt A := by
  let Z := (E P T)ᴴ * E P T
  let m (i j : ↥T) := i.val⁻¹ * j.val
  let R : Matrix (↥T) (↥T) ℂ := Matrix.of fun i j =>
    if disc (m i j) = 0 then Z i j else 0
  let J : Matrix (↥T) (↥T) ℂ := Matrix.of fun i j =>
    if disc (m i j) = 0 then 0 else Z i j
  have hR (i j : ↥T) : ‖R i j‖ ≤ if disc (m i j) = 0 then 2 * P.Q * B else 0 := by
    have h := gram_entry P T i j hb hr
    simp only [R, Matrix.of_apply, Z, m]
    split_ifs at * <;> simp_all only [norm_zero, le_refl]
  have hJ (i j : ↥T) : ‖J i j‖ ≤ V * B := by
    have h := gram_entry P T i j hb hr
    simp only [J, Matrix.of_apply, Z, m]
    split_ifs at *
    · rw [norm_zero]
      positivity
    · exact h.trans (mul_le_mul_of_nonneg_right (hd i j) hb)
  refine balanced_layer_frobSq_le _ _ R J ?_ (by positivity) ?_ ?_ (by positivity)
    ?_ P.Qpos.le ha hg
  · exact rotationGramSplit _ (fun i j => m i j 0 0) (fun i j => m i j 0 1)
      (fun i j => m i j 1 0) (fun i j => m i j 1 1)
  · intro i
    exact four (m i) (fun j k h => Subtype.ext (mul_left_cancel h))
      _ (by positivity) (hR i)
  · intro j
    exact four (fun i => m i j)
      (fun i k h => Subtype.ext (inv_injective (mul_right_cancel h)))
      _ (by positivity) (fun i => hR i j)
  · calc
      _ ≤ ∑ _i : ↥T, ∑ _j : ↥T, (V * B) ^ 2 := by
        exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hJ i j) _
      _ = _ := by simp [nsmul_eq_mul]; ring

def height (g : SL2Z) : ℝ := |(g 1 0 : ℝ)|

structure Band (S : Finset SL2Z) (r : ℕ) : Prop where
  pos : 1 ≤ r
  normal : ∀ i : ↥S, Normal i.val
  lo : ∀ i : ↥S, (r : ℤ) ≤ max (i.val 1 0) (i.val 1 1)
  hi : ∀ i : ↥S, max (i.val 1 0) (i.val 1 1) ≤ 2 * (r : ℤ)

theorem relative (s t : SL2Z) :
    let g := s * t⁻¹
    g 0 0 = s 0 0 * t 1 1 - s 0 1 * t 1 0 ∧
    g 0 1 = -s 0 0 * t 0 1 + s 0 1 * t 0 0 ∧
    g 1 0 = s 1 0 * t 1 1 - s 1 1 * t 1 0 ∧
    g 1 1 = -s 1 0 * t 0 1 + s 1 1 * t 0 0 := by
  let g := s * t⁻¹
  have e : s = g * t := (inv_mul_cancel_right s t).symm
  have ht := pair_det t
  have h00 : s 0 0 = g 0 0 * t 0 0 + g 0 1 * t 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun m : SL2Z => m 0 0) e
  have h01 : s 0 1 = g 0 0 * t 0 1 + g 0 1 * t 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun m : SL2Z => m 0 1) e
  have h10 : s 1 0 = g 1 0 * t 0 0 + g 1 1 * t 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun m : SL2Z => m 1 0) e
  have h11 : s 1 1 = g 1 0 * t 0 1 + g 1 1 * t 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun m : SL2Z => m 1 1) e
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -t 1 1 * h00 + t 1 0 * h01 - g 0 0 * ht
  · linear_combination t 0 1 * h00 - t 0 0 * h01 - g 0 1 * ht
  · linear_combination -t 1 1 * h10 + t 1 0 * h11 - g 1 0 * ht
  · linear_combination t 0 1 * h10 - t 0 0 * h11 - g 1 1 * ht

def mass (r : ℕ) : ℝ := (2 * (r : ℝ)) ^ 2

def support (S : Finset SL2Z) : Finset SL2Z :=
  (univ : Finset (↥S × ↥S)).image (fun p => rel p.1 p.2)

def count (S : Finset SL2Z) (g : SL2Z) : ℝ := ((fiber S g).card : ℝ)

theorem card_band {S : Finset SL2Z} {r : ℕ} (b : Band S r) :
    (S.card : ℝ) ≤ mass r := by
  let B := (Icc 1 (2 * r)) ×ˢ (Icc 1 (2 * r))
  have hmap : ∀ s ∈ S, ((s 1 0).toNat, (s 1 1).toNat) ∈ B := by
    intro s hs
    have hn : Normal s := b.normal ⟨s, hs⟩
    have hh : max (s 1 0) (s 1 1) ≤ 2 * (r : ℤ) := b.hi ⟨s, hs⟩
    have hc1 : 1 ≤ (s 1 0).toNat := by have := hn.c; omega
    have hd1 : 1 ≤ (s 1 1).toNat := by have := hn.d; omega
    have hc2 : (s 1 0).toNat ≤ 2 * r := by
      have : s 1 0 ≤ 2 * (r : ℤ) := le_trans (le_max_left _ _) hh
      omega
    have hd2 : (s 1 1).toNat ≤ 2 * r := by
      have : s 1 1 ≤ 2 * (r : ℤ) := le_trans (le_max_right _ _) hh
      omega
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hc1, hc2⟩, mem_Icc.mpr ⟨hd1, hd2⟩⟩
  have hinj : Set.InjOn (fun s : SL2Z => ((s 1 0).toNat, (s 1 1).toNat)) (S : Set SL2Z) := by
    intro s hs t ht he
    have hns : Normal s := b.normal ⟨s, hs⟩
    have hnt : Normal t := b.normal ⟨t, ht⟩
    have h1 : s 1 0 = t 1 0 := by
      have hfst : (s 1 0).toNat = (t 1 0).toNat := congrArg Prod.fst he
      have := hns.c; have := hnt.c; omega
    have h2 : s 1 1 = t 1 1 := by
      have hsnd : (s 1 1).toNat = (t 1 1).toNat := congrArg Prod.snd he
      have := hns.d; have := hnt.d; omega
    exact bottom_inj hns hnt (by rw [h1, h2])
  have hcard : S.card ≤ B.card := card_le_card_of_injOn _ hmap hinj
  have hB : B.card = (2 * r) ^ 2 := by
    simp [B, card_product, Nat.card_Icc, sq]
  rw [hB] at hcard
  unfold mass
  exact_mod_cast hcard

private theorem band_entry_le {r : ℕ} {s t : SL2Z} (hr : 1 ≤ r)
    (hns : Normal s) (hnt : Normal t)
    (hsl : (r : ℤ) ≤ max (s 1 0) (s 1 1)) (hsh : max (s 1 0) (s 1 1) ≤ 2 * (r : ℤ))
    (htl : (r : ℤ) ≤ max (t 1 0) (t 1 1)) (hth : max (t 1 0) (t 1 1) ≤ 2 * (r : ℤ)) :
    let g := s * t⁻¹
    height g ≤ mass r ∧ sl2MaxNorm g ≤ height g + 4 := by
  intro g
  obtain ⟨h00, h01, h10, h11⟩ := relative s t
  have hs10 : 1 ≤ s 1 0 ∧ s 1 0 ≤ 2 * (r : ℤ) := ⟨hns.c, le_trans (le_max_left _ _) hsh⟩
  have hs11 : 1 ≤ s 1 1 ∧ s 1 1 ≤ 2 * (r : ℤ) := ⟨hns.d, le_trans (le_max_right _ _) hsh⟩
  have ht10 : 1 ≤ t 1 0 ∧ t 1 0 ≤ 2 * (r : ℤ) := ⟨hnt.c, le_trans (le_max_left _ _) hth⟩
  have ht11 : 1 ≤ t 1 1 ∧ t 1 1 ≤ 2 * (r : ℤ) := ⟨hnt.d, le_trans (le_max_right _ _) hth⟩
  have hg10 : |g 1 0| ≤ (2 * (r : ℤ)) ^ 2 := by
    rw [h10, abs_le]
    constructor <;> nlinarith [hs10.1, hs10.2, hs11.1, hs11.2, ht10.1, ht10.2, ht11.1, ht11.2]
  have hdet_s := pair_det s
  have hdet_t := pair_det t
  have id_00_a : s 1 0 * g 0 0 = s 0 0 * g 1 0 + t 1 0 := by
    linear_combination s 1 0 * h00 - s 0 0 * h10 + t 1 0 * hdet_s
  have id_00_b : s 1 1 * g 0 0 = s 0 1 * g 1 0 + t 1 1 := by
    linear_combination s 1 1 * h00 - s 0 1 * h10 + t 1 1 * hdet_s
  have id_11_a : t 1 0 * g 1 1 = -t 0 0 * g 1 0 + s 1 0 := by
    linear_combination t 1 0 * h11 + t 0 0 * h10 + s 1 0 * hdet_t
  have id_11_b : t 1 1 * g 1 1 = -t 0 1 * g 1 0 + s 1 1 := by
    linear_combination t 1 1 * h11 + t 0 1 * h10 + s 1 1 * hdet_t
  have id_01_a : s 1 0 * g 0 1 = s 0 0 * g 1 1 - t 0 0 := by
    linear_combination s 1 0 * h01 - s 0 0 * h11 - t 0 0 * hdet_s
  have id_01_b : s 1 1 * g 0 1 = s 0 1 * g 1 1 - t 0 1 := by
    linear_combination s 1 1 * h01 - s 0 1 * h11 - t 0 1 * hdet_s
  have h_abs_div {p q x y z : ℤ} (hp : (r : ℤ) ≤ p) (hq0 : 0 ≤ q) (hqp : q ≤ p)
      (hz : |z| ≤ 2 * (r : ℤ)) (heq : p * x = q * y + z) : |x| ≤ |y| + 2 := by
    have hp0 : 0 < p := by omega
    have hab : p * |x| ≤ p * (|y| + 2) := by
      have h1 : p * |x| = |q * y + z| := by
        rw [← abs_of_pos hp0, ← abs_mul, heq]
      rw [h1]
      calc |q * y + z| ≤ |q * y| + |z| := abs_add_le _ _
        _ = q * |y| + |z| := by rw [abs_mul, abs_of_nonneg hq0]
        _ ≤ p * |y| + 2 * (r : ℤ) := by
            have := mul_le_mul_of_nonneg_right hqp (abs_nonneg y)
            linarith
        _ ≤ p * (|y| + 2) := by nlinarith
    nlinarith
  have hg00 : |g 0 0| ≤ |g 1 0| + 2 := by
    rcases le_max_iff.mp hsl with hs0 | hs1
    · exact h_abs_div hs0 hns.a.le hns.ac (by rw [abs_of_pos ht10.1]; exact ht10.2) id_00_a
    · exact h_abs_div hs1 hns.b hns.bd.le (by rw [abs_of_pos ht11.1]; exact ht11.2) id_00_b
  have hg11 : |g 1 1| ≤ |g 1 0| + 2 := by
    rcases le_max_iff.mp htl with ht0 | ht1
    · have h := h_abs_div ht0 hnt.a.le hnt.ac (by rw [abs_of_pos hs10.1]; exact hs10.2)
        (show t 1 0 * g 1 1 = t 0 0 * (-g 1 0) + s 1 0 by rw [id_11_a]; ring)
      simpa [abs_neg] using h
    · have h := h_abs_div ht1 hnt.b hnt.bd.le (by rw [abs_of_pos hs11.1]; exact hs11.2)
        (show t 1 1 * g 1 1 = t 0 1 * (-g 1 0) + s 1 1 by rw [id_11_b]; ring)
      simpa [abs_neg] using h
  have hg01 : |g 0 1| ≤ |g 1 1| + 2 := by
    rcases le_max_iff.mp hsl with hs0 | hs1
    · exact h_abs_div hs0 hns.a.le hns.ac
        (by rw [abs_neg, abs_of_pos hnt.a]; linarith [hnt.ac, ht10.2])
        (show s 1 0 * g 0 1 = s 0 0 * g 1 1 + (-t 0 0) by rw [id_01_a]; ring)
    · exact h_abs_div hs1 hns.b hns.bd.le
        (by rw [abs_neg, abs_of_nonneg hnt.b]; linarith [hnt.bd, ht11.2])
        (show s 1 1 * g 0 1 = s 0 1 * g 1 1 + (-t 0 1) by rw [id_01_b]; ring)
  have hmax : sl2MaxNorm g ≤ height g + 4 := by
    have h00' : (g 0 0).natAbs ≤ (g 1 0).natAbs + 4 := by
      have : ((g 0 0).natAbs : ℤ) ≤ ((g 1 0).natAbs : ℤ) + 4 := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs]; linarith
      exact_mod_cast this
    have h01' : (g 0 1).natAbs ≤ (g 1 0).natAbs + 4 := by
      have : ((g 0 1).natAbs : ℤ) ≤ ((g 1 0).natAbs : ℤ) + 4 := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs]; linarith
      exact_mod_cast this
    have h10' : (g 1 0).natAbs ≤ (g 1 0).natAbs + 4 := Nat.le_add_right _ _
    have h11' : (g 1 1).natAbs ≤ (g 1 0).natAbs + 4 := by
      have : ((g 1 1).natAbs : ℤ) ≤ ((g 1 0).natAbs : ℤ) + 4 := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs]; linarith
      exact_mod_cast this
    have hsz : slSize g ≤ (g 1 0).natAbs + 4 :=
      max_le h00' (max_le h01' (max_le h10' h11'))
    have hcast : ((slSize g : ℕ) : ℝ) ≤ (((g 1 0).natAbs + 4 : ℕ) : ℝ) := by exact_mod_cast hsz
    have hab : (((g 1 0).natAbs : ℕ) : ℝ) = |(g 1 0 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    unfold sl2MaxNorm height
    push_cast at hcast
    linarith
  refine ⟨?_, hmax⟩
  unfold height mass
  exact_mod_cast hg10

theorem count_le {S : Finset SL2Z} {r : ℕ} (b : Band S r) {g : SL2Z}
    (hg : g ∈ support S) :
    height g ≤ mass r ∧ sl2MaxNorm g ≤ height g + 4 ∧
    count S g * (1 + sl2MaxNorm g) ≤ 102 * mass r ∧
    count S g * height g ≤ 17 * mass r := by
  obtain ⟨⟨s, t⟩, _, rfl⟩ := mem_image.mp hg
  obtain ⟨hht, hnorm⟩ := band_entry_le b.pos (b.normal s) (b.normal t)
    (b.lo s) (b.hi s) (b.lo t) (b.hi t)
  change height (rel s t) ≤ mass r at hht
  change sl2MaxNorm (rel s t) ≤ height (rel s t) + 4 at hnorm
  have hmass_nn : 0 ≤ mass r := sq_nonneg _
  by_cases hc : (rel s t) 1 0 = 0
  · have hzero : height (rel s t) = 0 := by unfold height; simp [hc]
    have hst : s.val = t.val := by
      have h10 := (relative s.val t.val).2.2.1
      change (rel s t) 1 0 = s.val 1 0 * t.val 1 1 - s.val 1 1 * t.val 1 0 at h10
      exact bottom_inj (b.normal s) (b.normal t) (by linarith)
    have hone : rel s t = 1 := by unfold rel; rw [hst, mul_inv_cancel]
    have hnorm1 : sl2MaxNorm (rel s t) = 1 := by
      rw [hone]; unfold sl2MaxNorm slSize
      have h1 : (1 : SL2Z) 0 0 = 1 ∧ (1 : SL2Z) 0 1 = 0 ∧ (1 : SL2Z) 1 0 = 0 ∧ (1 : SL2Z) 1 1 = 1 := by
        simp [Matrix.one_apply]
      rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
      norm_num
    have hcnt : count S (rel s t) ≤ mass r := by
      have hsub : (fiber S (rel s t)).card ≤ S.card := by
        refine (card_le_card_of_injOn Prod.fst (fun p _ => mem_univ p.1) ?_).trans (by simp)
        intro p hp q hq he
        have hrp := recover hp
        have hrq := recover hq
        have hp2 : p.2.val = q.2.val := by
          have h1 : p.1.val = q.1.val := congrArg Subtype.val he
          rw [hrp, hrq] at h1
          exact mul_left_cancel h1
        exact Prod.ext he (Subtype.ext hp2)
      exact (Nat.cast_le.mpr hsub : count S (rel s t) ≤ (S.card : ℝ)).trans (card_band b)
    refine ⟨hht, hnorm, ?_, ?_⟩
    · rw [hnorm1]; linarith
    · rw [hzero, mul_zero]; positivity
  · have hpos : 1 ≤ height (rel s t) := by
      unfold height
      have : 1 ≤ |(rel s t) 1 0| := Int.one_le_abs hc
      exact_mod_cast this
    have hr0 : (0 : ℝ) < 4 * (r : ℝ) := by have := b.pos; positivity
    have hbot : ∀ i : ↥S, (bot i.val : ℝ) ≤ 4 * (r : ℝ) := by
      intro i
      have hh := b.hi i
      have h1 : i.val 1 0 ≤ 2 * (r : ℤ) := le_trans (le_max_left _ _) hh
      have h2 : i.val 1 1 ≤ 2 * (r : ℤ) := le_trans (le_max_right _ _) hh
      have : bot i.val ≤ 4 * (r : ℤ) := by unfold bot; linarith
      exact_mod_cast this
    have hmul := multiplicity S (rel s t) hr0 b.normal hbot hc
    have hcm : count S (rel s t) * height (rel s t) ≤ 17 * mass r := by
      have hp0 : 0 < height (rel s t) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hmul hp0.le
      change count S (rel s t) * height (rel s t) ≤
        (4 * (4 * (r : ℝ)) ^ 2 / height (rel s t) + 1) * height (rel s t) at h1
      rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at h1
      have h16 : 4 * (4 * (r : ℝ)) ^ 2 = 16 * mass r := by unfold mass; ring
      linarith
    have hcn : count S (rel s t) * (1 + sl2MaxNorm (rel s t)) ≤ 102 * mass r := by
      have hc0 : 0 ≤ count S (rel s t) := by unfold count; positivity
      have h6 : 1 + sl2MaxNorm (rel s t) ≤ 6 * height (rel s t) := by linarith
      calc count S (rel s t) * (1 + sl2MaxNorm (rel s t))
          ≤ count S (rel s t) * (6 * height (rel s t)) :=
            mul_le_mul_of_nonneg_left h6 hc0
        _ = 6 * (count S (rel s t) * height (rel s t)) := by ring
        _ ≤ 6 * (17 * mass r) := by linarith
        _ = 102 * mass r := by ring
    exact ⟨hht, hnorm, hcn, hcm⟩

def depth (P : CorrelationFamily) : ℕ := refDepth 0 (P.H ^ 2)

def minorCost (P : CorrelationFamily) : ℝ :=
  1280 * P.boxFactor (2 ^ depth P) * P.generic (2 ^ depth P) ^ 2 +
    1012 * P.rare ^ 2 * (depth P : ℝ)

def mainCost (P : CorrelationFamily) (δ : ℝ) (hd : 0 < δ) (G : ℝ) : ℝ :=
  ∑ k ∈ windows 6,
    (concrete_lemma2_autocorrelation_bound (η := δ / 10000) (by linarith)).choose *
    (1 + Real.log (windowR G k ^ 2)) *
    (P.H ^ 2 * P.H ^ 2) ^ (δ / 10000) * P.energyBound (windowJ 6) *
    multiplier k ^ (3 / 2 : ℝ)

def meanCost :=
  ∑ k ∈ windows 6, 40 * P.haarBound P.w.variation * multiplier k ^ 2

structure Scale (x δ U M W K : ℝ) (N : ℕ) : Prop where
  hx : 1 ≤ x
  hd : 0 < δ
  hu : 0 < U
  hw : 1 ≤ W
  hk : 1 ≤ K
  hmw : M * W = U
  hm : M = P.H ^ 2 * x ^ (δ / 2)
  hlo : P.H * x / 4 ≤ U * P.Q
  hhi : U * P.Q ≤ 4 * P.H * x
  hqh : (P.Q : ℝ) ^ 2 * P.H ^ 2 ≤ x ^ (1 - δ)
  hhq : P.H * x ^ δ ≤ P.Q
  hN : M * x ^ (δ / 50) < (2 : ℝ) ^ N
  small : minorCost P ≤ K
  large : ∀ G : ℝ, P.H ^ 2 ≤ G → G ≤ M * x ^ (δ / 50) → mainCost P δ hd G ≤ K
  mean : meanCost P ≤ K
  rare : P.rare ≤ K
  roots_le : ∀ a ∈ P.mods, ((roots a.val).card : ℝ) ≤ K
  div_le : ∀ s t : SL2Z, Cone ⌊Real.sqrt W⌋₊ s → Cone ⌊Real.sqrt W⌋₊ t →
    ((disc (s⁻¹ * t)).natAbs.divisors.card : ℝ) ≤ K

variable {P} {x δ U M W K : ℝ} {N : ℕ}

def target (P : CorrelationFamily) (x δ U : ℝ) :=
  U * (P.Q : ℝ) ^ 2 * x ^ (-(δ / 10))

theorem weaken (h : Scale P x δ U M W K N) {a : ℝ} (ha : δ / 10 ≤ a) :
    U * (P.Q : ℝ) ^ 2 * x ^ (-a) ≤ target P x δ U := by
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.hx (neg_le_neg ha))
    (mul_nonneg h.hu.le (sq_nonneg _))

theorem sqpay {w y z : ℝ} (hp : 0 ≤ w) (hy : 0 ≤ y) (h : w * Real.sqrt y ≤ z) :
    w ^ 2 * y ≤ z ^ 2 := by
  simpa only [mul_pow, Real.sq_sqrt hy] using
    pow_le_pow_left₀ (mul_nonneg hp (Real.sqrt_nonneg _)) h 2

theorem dyadic {y : ℝ} (hy : 1 ≤ y) (hN : y < (2 : ℝ) ^ N) :
    ∃ n ∈ range N, (2 : ℝ) ^ n ≤ y ∧ y < 2 * (2 : ℝ) ^ n := by
  let n := Nat.log 2 ⌊y⌋₊
  have lo : (2 : ℝ) ^ n ≤ y := by
    have hf : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
    have he : (2 : ℕ) ^ n ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast he : (2 : ℝ) ^ n ≤ ↑⌊y⌋₊)
      (Nat.floor_le (by linarith))
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) ⌊y⌋₊
  have hi' : y < (2 : ℝ) ^ (n + 1) := by
    have hh : y < (↑((2 : ℕ) ^ (n + 1)) : ℝ) :=
      (Nat.floor_lt (by linarith)).mp hi
    exact_mod_cast hh
  refine ⟨n,mem_range.mpr ?_,lo,by rw [pow_succ] at hi'; linarith⟩
  by_contra! hn
  exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn))
    (lo.trans_lt hN)

def fee (P : CorrelationFamily) (W : ℝ) (S : Finset SL2Z) (g : SL2Z) :=
  (W * (P.Q : ℝ) ^ 2) ^ 2 * (count S g * P.corr g ^ 2)

variable {S : Finset SL2Z} {r : ℕ}

theorem minor (h : Scale P x δ U M W K N) (b : Band S r)
    (hr : mass r ≤ M * x ^ (δ / 50)) (A : Finset SL2Z)
    (ha : ∀ g ∈ A, g ∈ support S ∧ height g < P.H ^ 2) :
    ∑ g ∈ A, fee P W S g ≤ 102 * K * target P x δ U ^ 2 := by
  have hh : 1 ≤ P.H ^ 2 := one_le_pow₀ P.Hge
  have hu (g) (hg : g ∈ A) : slSize g < 2 ^ depth P := by
    have he := (count_le b (ha g hg).1).2.1
    have ht : slSize g ≤ refRadius 0 (P.H ^ 2) := by
      apply Nat.le_floor
      change sl2MaxNorm g ≤ _
      have ht := (ha g hg).2
      norm_num [shearFactor]
      linarith
    exact ht.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  have hl : ∑ g ∈ A, P.plus g ^ 2 / (1 + sl2MaxNorm g) ≤ K * P.H ^ 2 := by
    refine (P.lemma1 A (depth P) hu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right h.small (sq_nonneg _)))
    have hd : ((2 ^ depth P : ℕ) : ℝ) ≤ 1280 * P.H ^ 2 := by
      have h1 := depth_le 0 hh
      rw [depth]
      push_cast
      norm_num [shearFactor] at h1
      linarith
    have hf : 0 ≤ P.boxFactor (2 ^ depth P) := by
      unfold CorrelationFamily.boxFactor
      positivity
    unfold minorCost
    linarith only [mul_le_mul_of_nonneg_left hd
      (mul_nonneg hf (sq_nonneg (P.generic (2 ^ depth P))))]
  have hw : 0 < W := zero_lt_one.trans_le h.hw
  have hk : 0 < K := zero_lt_one.trans_le h.hk
  have hm : 0 ≤ mass r := sq_nonneg _
  have hs := sqpay (show 0 ≤ W * (P.Q : ℝ) ^ 2 by positivity)
    (mul_nonneg hm (sq_nonneg _))
    ((typeII_small_radius_saving h.hx h.hd h.hu P.Qpos P.Hge h.hmw h.hm hr).trans
      (weaken h (by linarith [h.hd])))
  calc
    _ ≤ (W * (P.Q : ℝ) ^ 2) ^ 2 * (102 * mass r) *
        ∑ g ∈ A, P.plus g ^ 2 / (1 + sl2MaxNorm g) := by
      rw [mul_sum]
      apply sum_le_sum
      intro g hg
      have hn : 0 ≤ count S g := by unfold count; positivity
      have hz : 0 ≤ sl2MaxNorm g := by unfold sl2MaxNorm; positivity
      unfold fee
      rw [mul_assoc _ (102 * mass r), ← mul_div_assoc (102 * mass r)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [le_div_iff₀ (by positivity), mul_right_comm (count S g)]
      exact mul_le_mul (count_le b (ha g hg).1).2.2.1
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) (corr_le P g) 2)
        (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hl (show
        0 ≤ (W * (P.Q : ℝ) ^ 2) ^ 2 * (102 * mass r) by positivity)
      linarith only [h₁, mul_le_mul_of_nonneg_left hs (show 0 ≤ 102 * K by positivity)]

theorem major (h : Scale P x δ U M W K N) (b : Band S r)
    (hr : mass r ≤ M * x ^ (δ / 50)) {G : ℝ} (hg : P.H ^ 2 ≤ G) (hl : G ≤ mass r)
    (A : Finset SL2Z) (ha : ∀ g ∈ A, g ∈ support S ∧ G ≤ height g ∧ height g < 2 * G) :
    ∑ g ∈ A, fee P W S g ≤ 34 * K * target P x δ U ^ 2 := by
  have hp : 1 ≤ G := (one_le_pow₀ P.Hge).trans hg
  have gp := zero_lt_one.trans_le hp
  have mp := gp.trans_le hl
  have hw := zero_lt_one.trans_le h.hw
  have hk := zero_lt_one.trans_le h.hk
  have hh := P.Hnn
  have hv : 0 ≤ P.w.variation := sum_nonneg (fun _ _ => abs_nonneg _)
  have hs : A ⊆ slShell 6 G := by
    intro g he
    obtain ⟨h₀,h₁,h₂⟩ := ha g he
    exact slShell_mem.mpr ⟨h₁,h₂,by linarith [(count_le b h₀).2.1]⟩
  let X := G ^ (3 / 2 : ℝ) * P.H
  let Y := G ^ 2 * P.H ^ 2 / (P.Q : ℝ) ^ 2
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have he : ∑ g ∈ A, P.corr g ^ 2 ≤ K * X + K * Y := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
    have H := (concrete_lemma2_autocorrelation_bound (η := δ / 10000)
      (by linarith [h.hd])).choose_spec.2 P (C₀ := 6) (by norm_num) hg hv le_rfl
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_right (h.large G hg (hl.trans hr)) hx)
      (mul_le_mul_of_nonneg_right h.mean hy))
  let w := W * (P.Q : ℝ) ^ 2
  have wp : 0 ≤ w := by unfold w; positivity
  have h₁ := sqpay wp (show 0 ≤ mass r / G * X by positivity)
    (typeII_large_radius_term1_saving h.hx h.hd h.hu P.Qpos P.Hge h.hmw h.hm mp hr gp hl)
  have h₂ := sqpay wp (show 0 ≤ mass r / G * Y by positivity)
    ((typeII_large_radius_term2_saving h.hx h.hd h.hu P.Qpos P.Hge h.hmw mp hr gp hl h.hhq).trans
      (weaken h (by linarith [h.hd])))
  change w ^ 2 * (mass r / G * X) ≤ target P x δ U ^ 2 at h₁
  calc
    _ ≤ w ^ 2 * (17 * (mass r / G)) * ∑ g ∈ A, P.corr g ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro g hg
      unfold fee
      rw [← mul_assoc _ (count S g)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← mul_div_assoc, le_div_iff₀ gp]
      exact (mul_le_mul_of_nonneg_left (ha g hg).2.1 (by unfold count; positivity)).trans
        (count_le b (ha g hg).1).2.2.2
    _ ≤ _ := by
      have h₃ := mul_le_mul_of_nonneg_left he
        (show 0 ≤ w ^ 2 * (17 * (mass r / G)) by positivity)
      linarith only [h₃, mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (show 0 ≤ 17 * K by positivity)]

theorem group_cost {ι : Type} (A : Finset ι) (f : ι → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (p : ℕ → ι → Prop) (hc : ∀ i ∈ A, ∃ n ∈ range N, p n i)
    (hu : ∀ n ∈ range N, ∀ T : Finset ι, (∀ i ∈ T, i ∈ A ∧ p n i) →
      ∑ i ∈ T, f i ≤ B) : ∑ i ∈ A, f i ≤ N * B := by
  choose! k hk hp using hc
  rw [← sum_fiberwise_of_maps_to (g := k) hk f]
  calc
    _ ≤ ∑ _n ∈ range N, B := by
      apply sum_le_sum
      intro n hn
      apply hu n hn
      intro i hi
      obtain ⟨h,e⟩ := mem_filter.mp hi
      exact ⟨h,e ▸ hp i h⟩
    _ = _ := by simp [nsmul_eq_mul]

def loss (N : ℕ) (K : ℝ) := Real.sqrt ((102 + 34 * (N : ℝ)) * K)

theorem energy (h : Scale P x δ U M W K N) (b : Band S r)
    (hr : mass r ≤ M * x ^ (δ / 50)) :
    W * (P.Q : ℝ) ^ 2 * Real.sqrt (∑ g ∈ support S, count S g * P.corr g ^ 2) ≤
      loss N K * target P x δ U := by
  let A := support S
  let B := A.filter fun g => ¬ height g < P.H ^ 2
  have hk := zero_lt_one.trans_le h.hk
  have h₀ : ∑ g ∈ B, fee P W S g ≤ N * (34 * K * target P x δ U ^ 2) := by
    apply group_cost B _ _ (by positivity) (fun n g =>
      P.H ^ 2 * 2 ^ n ≤ height g ∧ height g < 2 * (P.H ^ 2 * 2 ^ n))
    · intro g hg
      obtain ⟨hg,he⟩ := mem_filter.mp hg
      have hh : 1 ≤ P.H ^ 2 := one_le_pow₀ P.Hge
      have hp := zero_lt_one.trans_le hh
      obtain ⟨n,hn,hl,hu⟩ := dyadic (N := N)
        (show 1 ≤ height g / P.H ^ 2 from (one_le_div hp).mpr (le_of_not_gt he))
        ((div_le_self (by unfold height; positivity) hh).trans_lt
          (((count_le b hg).1.trans hr).trans_lt h.hN))
      exact ⟨n,hn,by linarith [(le_div_iff₀ hp).mp hl],
        by linarith [(div_lt_iff₀ hp).mp hu]⟩
    · intro n hn T ht
      rcases T.eq_empty_or_nonempty with he | ⟨g,hg⟩
      · rw [he,sum_empty]
        positivity
      have hi (u) (hu : u ∈ T) : u ∈ support S := (mem_filter.mp (ht u hu).1).1
      exact major h b hr (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀
        (by norm_num : (1 : ℝ) ≤ 2))) ((ht g hg).2.1.trans (count_le b (hi g hg)).1)
        T (fun u hu => ⟨hi u hu,(ht u hu).2⟩)
  have hs : ∑ g ∈ A, fee P W S g ≤ (102 + 34 * (N : ℝ)) * K * target P x δ U ^ 2 := by
    rw [← sum_filter_add_sum_filter_not A (fun g => height g < P.H ^ 2)]
    exact (add_le_add (minor h b hr _ (fun _ hg => mem_filter.mp hg)) h₀).trans_eq (by ring)
  have hx := zero_lt_one.trans_le h.hx
  have hn : 0 ≤ target P x δ U := by
    have := h.hu
    unfold target
    positivity
  have hm : 0 ≤ ∑ g ∈ support S, count S g * P.corr g ^ 2 :=
    sum_nonneg fun _ _ => by unfold count; positivity
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [mul_pow, Real.sq_sqrt hm, mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity), mul_sum]
  exact hs

def balanceCost (N : ℕ) (K : ℝ) := 32 * K ^ 2 + 2 * K ^ 2 * loss N K

theorem balanced (h : Scale P x δ U M W K N) (b : Band S r)
    (hr : mass r ≤ M * x ^ (δ / 50)) (T : Finset SL2Z)
    (ht : ∀ t ∈ T, Cone ⌊Real.sqrt W⌋₊ t) (hv : (T.card : ℝ) ≤ 2 * W) :
    frobSq (D P S * E P T) ≤ balanceCost N K * target P x δ U := by
  let A := ∑ g ∈ support S, count S g * P.corr g ^ 2
  have hA : 0 ≤ A := sum_nonneg fun g _ => by unfold count; positivity
  have hDD : frobSq (D P S * (D P S)ᴴ) ≤ (P.Q : ℝ) ^ 4 * A := by
    have hy := frobSq_gram_le_multiplicity_sum (D P S) P.Q rel
      (fun g => (P.corr g : ℂ)) (support S) (count S)
      (fun i j => mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩) (gram P S) (fun _ _ => le_rfl)
    simpa only [A,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hy
  have hk := zero_lt_one.trans_le h.hk
  refine (split_bound P S T hk.le hk.le hA h.roots_le
    (fun i j => h.div_le _ _ (ht _ i.property) (ht _ j.property)) hDD).trans ?_
  have hd : frobSq (D P S) ≤ mass r * ((P.Q : ℝ) ^ 2 * (K * P.H)) := by
    have hh := P.Hnn
    have hp : 0 ≤ P.rare := by unfold CorrelationFamily.rare; positivity
    have hm : 0 ≤ mass r := sq_nonneg _
    exact (normD P S).trans (mul_le_mul (card_band b)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.rare hh) (sq_nonneg _))
      (by positivity) hm)
  have he := typeII_rotation_term_saving h.hx h.hd h.hu P.Qpos P.Hge h.hhi h.hlo
    h.hqh h.hm hr
  have ha : (P.Q : ℝ) * (mass r * (P.Q : ℝ) ^ 2 * P.H) ≤ 4 * target P x δ U := by
    linarith only [he,weaken h (a := δ / 4) (by linarith [h.hd])]
  have hb : W * (P.Q : ℝ) ^ 2 * Real.sqrt A ≤ loss N K * target P x δ U :=
    energy h b hr
  unfold balanceCost
  linarith only [mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 4 * (2 * (P.Q : ℝ) * K) by positivity),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 8 * K ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hv
      (show 0 ≤ K * K * (P.Q : ℝ) ^ 2 * Real.sqrt A by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * K ^ 2 by positivity)]

theorem card_tau (T : Finset SL2Z) {L : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ t ∈ T, Cone L t ∧ (L : ℤ) < top t + bot t ∧
      (↑(min (top t) (bot t)) : ℝ) ≤ B) : (T.card : ℝ) ≤ 2 * B * B := by
  apply rect T (fun t => min (top t) (bot t)) (fun t => (L : ℤ) + 1 - max (top t) (bot t))
    (fun t => decide (top t ≤ bot t)) hb hb
  · intro t h
    obtain ⟨hc,hs,he⟩ := ht t h
    have hu := hc.u
    have hv := hc.v
    have h₁ : 0 < top t := add_pos_of_pos_of_nonneg hc.a hc.b
    have h₂ : 0 < bot t := add_pos_of_nonneg_of_pos hc.c hc.d
    exact ⟨by omega,he,by omega,le_trans (Int.cast_le.mpr (by omega)) he⟩
  · intro s hs t ht' h k e
    simp only [decide_eq_decide] at e
    exact cone_inj (ht s hs).1 (ht t ht').1 (by omega) (by omega)

theorem card_delta (S : Finset SL2Z) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ∀ s ∈ S, Normal s ∧ (↑(min (s 1 0) (s 1 1)) : ℝ) ≤ A ∧
      (↑(max (s 1 0) (s 1 1)) : ℝ) ≤ B) : (S.card : ℝ) ≤ 2 * A * B := by
  apply rect S (fun s => min (s 1 0) (s 1 1)) (fun s => max (s 1 0) (s 1 1))
    (fun s => decide (s 1 0 ≤ s 1 1)) ha hb
  · intro s h
    obtain ⟨hn,h₁,h₂⟩ := hs s h
    exact ⟨lt_min hn.c hn.d,h₁,lt_of_lt_of_le hn.c (le_max_left _ _),h₂⟩
  · intro s h t k h₁ h₂ e
    simp only [decide_eq_decide] at e
    exact bottom_inj (hs s h).1 (hs t k).1 (by
      rw [show s 1 0 = t 1 0 by omega, show s 1 1 = t 1 1 by omega])

def cutoff (W : ℝ) := ⌊Real.sqrt W⌋₊

structure Row (U W : ℝ) (g : SL2Z) : Prop where
  normal : Normal g
  lo : 2 * (cutoff W : ℤ) < bot g
  hi : (bot g : ℝ) ≤ 4 * Real.sqrt U

theorem row_counts {s t : SL2Z} (h : Scale P x δ U M W K N)
    (hs : Normal s) (ht : Cone (cutoff W) t) (he : (cutoff W : ℤ) < top t + bot t)
    (hu : (bot (s * t) : ℝ) ≤ 4 * Real.sqrt U) (hr : 1 ≤ r)
    (hl : (r : ℤ) ≤ max (s 1 0) (s 1 1)) :
    (↑(min (s 1 0) (s 1 1)) : ℝ) ≤ 8 * Real.sqrt M ∧
    (↑(min (top t) (bot t)) : ℝ) ≤ 4 * Real.sqrt U / r := by
  have hp := zero_lt_one.trans_le h.hw
  have hm : 0 < M := pos_of_mul_pos_left (h.hmw.symm ▸ h.hu) hp.le
  have hw := Real.sqrt_pos.mpr hp
  have ht₁ : 0 < top t := add_pos_of_pos_of_nonneg ht.a ht.b
  have ht₂ : 0 < bot t := add_pos_of_nonneg_of_pos ht.c ht.d
  have h₀ : (min (s 1 0) (s 1 1)) * (top t + bot t) ≤ bot (s * t) := by
    rw [product_bot,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₁.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) ht₂.le)
  have h₁ : min (top t) (bot t) * (r : ℤ) ≤ bot (s * t) := by
    rw [product_bot]
    refine (mul_le_mul_of_nonneg_left hl (lt_min ht₁ ht₂).le).trans ?_
    rcases le_total (s 1 0) (s 1 1) with k | k
    · rw [max_eq_right k]
      nlinarith [min_le_right (top t) (bot t), hs.c, hs.d]
    · rw [max_eq_left k]
      nlinarith [min_le_left (top t) (bot t), hs.c, hs.d]
  constructor
  · have hw' : Real.sqrt W ≤ ((top t + bot t : ℤ) : ℝ) := by
      refine (Nat.lt_floor_add_one _).le.trans ?_
      exact_mod_cast (show (cutoff W : ℤ) + 1 ≤ top t + bot t by omega)
    have hx : 0 ≤ (↑(min (s 1 0) (s 1 1)) : ℝ) := by
      exact_mod_cast (lt_min hs.c hs.d).le
    apply le_of_mul_le_mul_right _ hw
    refine (mul_le_mul_of_nonneg_left hw' hx).trans (le_trans
      (by exact_mod_cast h₀ : _ ≤ (bot (s * t) : ℝ)) (hu.trans ?_))
    rw [← h.hmw,Real.sqrt_mul hm.le]
    nlinarith [Real.sqrt_nonneg M]
  · have hp' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    exact (le_div_iff₀ hp').mpr (le_trans (by exact_mod_cast h₁) hu)

def expense (N : ℕ) (K : ℝ) := balanceCost N K + 2048 * K ^ 2

theorem tail_count (h : Scale P x δ U M W K N) (hr : 1 ≤ r)
    (he : M * x ^ (δ / 50) < mass r) :
    2 * (8 * Real.sqrt M) * (2 * r) *
      (2 * (4 * Real.sqrt U / r) * (4 * Real.sqrt U / r)) ≤
      2048 * U * x ^ (-(δ / 100)) := by
  have hx := zero_lt_one.trans_le h.hx
  have hu := h.hu
  have hm : 0 < M := by
    rw [h.hm]
    have := zero_lt_one.trans_le P.Hge
    positivity
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hz : Real.sqrt M * x ^ (δ / 100) ≤ 2 * r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm.le, sq, ← Real.rpow_add hx,
      show δ / 100 + δ / 100 = δ / 50 by ring]
    exact he.le
  rw [Real.rpow_neg hx.le]
  have hy := Real.rpow_pos_of_pos hx (δ / 100)
  calc
    _ = 1024 * U * Real.sqrt M / r := by
      rw [show 2 * (8 * Real.sqrt M) * (2 * (r : ℝ)) *
        (2 * (4 * Real.sqrt U / r) * (4 * Real.sqrt U / r)) =
          1024 * Real.sqrt U ^ 2 * Real.sqrt M / r by field_simp; ring, Real.sq_sqrt hu.le]
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hp hy]
      linarith only [mul_le_mul_of_nonneg_right hz hu.le]

theorem total (h : Scale P x δ U M W K N) (hN : 4 * Real.sqrt U < (2 : ℝ) ^ N)
    (A : Finset SL2Z) (ha : ∀ g ∈ A, Row U W g)
    (hp : ∀ g ∈ A, ‖linear P g‖ ≤ K * P.Q) :
    ∑ g ∈ A, ‖linear P g‖ ^ 2 ≤
      N * (expense N K * (U * (P.Q : ℝ) ^ 2 * x ^ (-(δ / 100)))) := by
  have hw := zero_lt_one.trans_le h.hw
  have hu := h.hu
  have hx := zero_lt_one.trans_le h.hx
  have hk := zero_lt_one.trans_le h.hk
  have hl : 1 ≤ cutoff W := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr h.hw)
  have hf (g) (hg : g ∈ A) := factor _ hl g (ha g hg).normal (ha g hg).lo
  choose! s t he hs ht hc using hf
  let y (g : SL2Z) : ℝ := ↑(max (s g 1 0) (s g 1 1))
  have hy (g) (hg : g ∈ A) : 1 ≤ y g ∧ y g < (2 : ℝ) ^ N := by
    have h₁ := hs g hg
    have h₂ := ht g hg
    have ht₁ : 0 < top (t g) := add_pos_of_pos_of_nonneg h₂.a h₂.b
    have ht₂ : 0 < bot (t g) := add_pos_of_nonneg_of_pos h₂.c h₂.d
    obtain ⟨h₃,h₄,_⟩ := h₁
    have hh : max (s g 1 0) (s g 1 1) ≤ bot g := by
      have h₅ := congrArg bot (he g hg)
      rw [product_bot] at h₅
      apply max_le <;> nlinarith [show 1 ≤ top (t g) by omega,
        show 1 ≤ bot (t g) by omega]
    exact ⟨by unfold y; exact_mod_cast (show 1 ≤ max (s g 1 0) (s g 1 1) by omega),
      (Int.cast_le.mpr hh).trans_lt ((ha g hg).hi.trans_lt hN)⟩
  have he0 : 0 ≤ balanceCost N K := by unfold balanceCost loss; positivity
  have hnn : 0 ≤ expense N K := by unfold expense; positivity
  apply group_cost A _ _ (by positivity) (fun n g => (2 : ℝ) ^ n ≤ y g ∧
    y g < 2 * (2 : ℝ) ^ n) (fun g hg => dyadic (hy g hg).1 (hy g hg).2)
  intro n hn B hb
  let r := (2 : ℕ) ^ n
  have hr : 1 ≤ r := one_le_pow₀ (by decide)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  let S := B.image s
  let T := B.image t
  have bounds (g) (hg : g ∈ B) :
      (r : ℤ) ≤ max (s g 1 0) (s g 1 1) ∧ max (s g 1 0) (s g 1 1) ≤ 2 * (r : ℤ) := by
    obtain ⟨h₁,h₂⟩ := (hb g hg).2
    unfold y at h₁ h₂
    unfold r
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂.le⟩
  have counts (g) (hg : g ∈ B) := row_counts h (hs g (hb g hg).1)
    (ht g (hb g hg).1) (hc g (hb g hg).1)
    (by rw [← he g (hb g hg).1]; exact (ha g (hb g hg).1).hi) hr (bounds g hg).1
  have bf : Band S r := by
    refine ⟨hr,?_,?_,?_⟩ <;> rintro ⟨a,ha⟩ <;> obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    · exact hs g (hb g hg).1
    · exact (bounds g hg).1
    · exact (bounds g hg).2
  have tf (u) (hu : u ∈ T) : Cone (cutoff W) u ∧ (cutoff W : ℤ) < top u + bot u := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
    exact ⟨ht g (hb g hg).1,hc g (hb g hg).1⟩
  let f (g : SL2Z) := (s g,t g)
  have hin : Set.InjOn f B := by
    intro i hi j hj hij
    have e := congrArg (fun p : SL2Z × SL2Z => p.1 * p.2) hij
    exact (he i (hb i hi).1).trans (e.trans (he j (hb j hj).1).symm)
  have hmap : B.image f ⊆ S ×ˢ T := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hg,mem_image_of_mem _ hg⟩
  by_cases hm : mass r ≤ M * x ^ (δ / 50)
  · have hv : (T.card : ℝ) ≤ 2 * W := by
      refine (card_tau (L := cutoff W) T (Real.sqrt_nonneg W) ?_).trans_eq ?_
      · intro u hu
        obtain ⟨h₁,h₂⟩ := tf u hu
        exact ⟨h₁,h₂,(Int.cast_le.mpr ((min_le_left _ _).trans h₁.u)).trans
          (by simpa [cutoff] using Nat.floor_le (Real.sqrt_nonneg W))⟩
      · rw [mul_assoc,Real.mul_self_sqrt hw.le]
    have hv' := balanced h bf hm T (fun u hu => (tf u hu).1) hv
    have hid : frobSq (D P S * E P T) =
        ∑ p ∈ S ×ˢ T, ‖linear P (p.1 * p.2)‖ ^ 2 := by
      rw [frobSq,sum_product]
      simp_rw [product]
      rw [← sum_attach S]
      apply sum_congr rfl
      intro i _
      exact sum_attach T (fun j => ‖linear P (i.val * j)‖ ^ 2)
    rw [hid] at hv'
    refine (sum_le_sum_of_injOn (f := fun g => ‖linear P g‖ ^ 2)
      (g := fun p : SL2Z × SL2Z => ‖linear P (p.1 * p.2)‖ ^ 2) f hin hmap
      (fun i hi => le_of_eq (congrArg (fun z => ‖linear P z‖ ^ 2) (he i (hb i hi).1)))
      (fun _ _ _ => sq_nonneg _)).trans (hv'.trans ?_)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.hx
        (show -(δ / 10) ≤ -(δ / 100) by linarith [h.hd])) (by positivity))
      (by unfold target; positivity) hnn
  · have hs' : (S.card : ℝ) ≤ 2 * (8 * Real.sqrt M) * (2 * r) := by
      apply card_delta S (by positivity) (by positivity)
      intro u hu
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
      exact ⟨hs g (hb g hg).1,(counts g hg).1,by exact_mod_cast (bounds g hg).2⟩
    have ht' := card_tau T (show 0 ≤ 4 * Real.sqrt U / r by positivity)
      (L := cutoff W) (by
        intro u hu
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
        exact ⟨ht g (hb g hg).1,hc g (hb g hg).1,(counts g hg).2⟩)
    have hc' := card_le_card hmap
    rw [card_image_of_injOn hin,card_product] at hc'
    have hd : (B.card : ℝ) ≤ 2048 * U * x ^ (-(δ / 100)) :=
      (show (B.card : ℝ) ≤ S.card * (T.card : ℝ) by exact_mod_cast hc').trans
        ((mul_le_mul hs' ht' (by positivity) (by positivity)).trans
          (tail_count h hr (lt_of_not_ge hm)))
    calc
      _ ≤ ∑ _g ∈ B, (K * (P.Q : ℝ)) ^ 2 := sum_le_sum fun g hg =>
        pow_le_pow_left₀ (norm_nonneg _) (hp g (hb g hg).1) 2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        unfold expense
        linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (K * (P.Q : ℝ))),
          mul_nonneg he0
            (show 0 ≤ U * (P.Q : ℝ) ^ 2 * x ^ (-(δ / 100)) by positivity)]

theorem expense_bound {N : ℕ} {K x δ : ℝ}
    (hk : 1 ≤ K) (hn : (N : ℝ) ≤ K) (hx : 1 ≤ x) (hs : K ≤ x ^ (δ / 800)) :
    N * expense N K ≤ 2200 * x ^ (δ / 200) := by
  have h0 := zero_lt_one.trans_le hk
  have hl : loss N K ≤ 12 * K := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hn h0.le]
  have he : expense N K ≤ 2200 * K ^ 3 := by
    unfold expense balanceCost
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg K),
      mul_le_mul_of_nonneg_left hk (sq_nonneg K),sq_nonneg K]
  calc
    _ ≤ K * (2200 * K ^ 3) := mul_le_mul hn he
      (by unfold expense balanceCost loss; positivity) h0.le
    _ = 2200 * K ^ 4 := by ring
    _ ≤ 2200 * (x ^ (δ / 800)) ^ 4 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hx),
        show δ / 800 * ((4 : ℕ) : ℝ) = δ / 200 by norm_num; ring]

end FareyGram

open FareyGram
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped MatrixGroups

theorem typeII_linear_form_l2_saving (P : CorrelationFamily) {x δ U M W K : ℝ} {N : ℕ}
    (h : Scale P x δ U M W K N) (hN : 4 * Real.sqrt U < (2 : ℝ) ^ N)
    (hn : (N : ℝ) ≤ K) (hs : K ≤ x ^ (δ / 800))
    (A : Finset SL2Z) (ha : ∀ g ∈ A, Row U W g)
    (hp : ∀ g ∈ A, ‖linear P g‖ ≤ K * P.Q) :
    ∑ g ∈ A, ‖linear P g‖ ^ 2 ≤
      2200 * U * (P.Q : ℝ) ^ 2 * x ^ (-(δ / 200)) := by
  have hx := zero_lt_one.trans_le h.hx
  have hu := h.hu
  refine (total h hN A ha hp).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (expense_bound h.hk hn h.hx hs)
    (by positivity)).trans_eq ?_
  calc
    _ = 2200 * U * (P.Q : ℝ) ^ 2 *
        (x ^ (δ / 200) * x ^ (-(δ / 100))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, show δ / 200 + -(δ / 100) = -(δ / 200) by ring]

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
