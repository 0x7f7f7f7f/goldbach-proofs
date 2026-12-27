import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Defs

/- Common-divisor counts using the rectangular setup, heads_low and level_spec
   from allezgavin's Sun24ExceptionalSet11Part16. -/
open Finset S24
open scoped Classical
namespace OP

private lemma boxCRT {L p : ℕ} (h : p.Coprime L) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (x : ℕ) : ∃ a : ℕ, a < L*p ∧ ∀ z : ℕ,
      (z ≡ x [MOD L] ∧ p ∣ z) ↔ z ≡ a [MOD L*p] := by
  let a := Nat.chineseRemainder h.symm x 0
  refine ⟨a.val, Nat.chineseRemainder_lt_mul h.symm x 0 (Nat.ne_of_gt hL) (Nat.ne_of_gt hp), fun z => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h.symm, ← Nat.modEq_zero_iff_dvd]
  unfold Nat.ModEq
  rw [a.property.1, a.property.2]

theorem divBox_rect {L p : ℕ} (h : p.Coprime L) (hp : 1 ≤ p) (hL : 1 ≤ L) (P x y : ℕ) :
    ∃ a b : ℕ, a < L*p ∧ b < L*p ∧ divBox (rect L x y P P) p = rect (L*p) a b P P := by
  obtain ⟨a, ha, ea⟩ := boxCRT h hp hL x
  obtain ⟨b, hb, eb⟩ := boxCRT h hp hL y
  refine ⟨a, b, ha, hb, ?_⟩
  ext z
  simp only [divBox, rect, seg, mem_filter, mem_product]
  unfold Nat.ModEq at ea eb
  rw [← ea, ← eb]
  tauto

private lemma boxSegUpper {M P : ℕ} (hm : M ≤ P) (x : ℕ) :
    (seg M x P).card * M ≤ 2 * P := by
  have hc : (seg M x P).card ≤ (range (P/M+1)).card := by
    apply card_le_card_of_injOn (fun z => z / M)
    · intro z hz
      have hz' := mem_range.mp (mem_filter.mp hz).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hz')))
    · intro z hz w hw he
      have hr := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
      change z / M = w / M at he
      rw [← Nat.mod_add_div z M, ← Nat.mod_add_div w M, hr, he]
  have hd := Nat.div_mul_le_self P M
  rw [card_range] at hc
  calc
    _ ≤ (P/M+1)*M := Nat.mul_le_mul_right _ hc
    _ ≤ 2*P := by rw [add_mul, one_mul]; omega

private lemma boxUpper {M P : ℕ} (hm : M ≤ P) (x y : ℕ) :
    ((rect M x y P P).card : ℝ) * (M:ℝ)^2 ≤ 4 * (P:ℝ)^2 := by
  have h : (rect M x y P P).card * M^2 ≤ 4 * P^2 := by
    rw [rect, card_product, pow_two, mul_mul_mul_comm]
    calc
      _ ≤ (2*P)*(2*P) := Nat.mul_le_mul (boxSegUpper hm x) (boxSegUpper hm y)
      _ = _ := by ring
  exact_mod_cast h

private lemma boxTail {T Y : ℕ} (ht : 1 ≤ T) :
    ∑ p ∈ Ioc T Y, (1:ℝ)/(p:ℝ)^2 ≤ 1/(T:ℝ) := by
  by_cases h : T ≤ Y
  · let f (k : ℕ) := -(1/(k:ℝ))
    have he : Ioc T Y = Ico (T+1) (Y+1) := by
      ext k
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [he]
    calc
      _ ≤ ∑ p ∈ Ico (T+1) (Y+1), (f p - f (p-1)) := by
        apply sum_le_sum
        intro p hp
        have hp' : (1:ℝ) < p := by
          exact_mod_cast (show 1 < p by have := (mem_Ico.mp hp).1; omega)
        have hp0 : (0:ℝ) < p := by linarith
        have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
        dsimp [f]
        rw [Nat.cast_sub (by have := (mem_Ico.mp hp).1; omega : 1 ≤ p), Nat.cast_one]
        field_simp
        nlinarith
      _ = f Y - f T := by
        rw [← sum_Ico_sub f h]
        apply sum_bij (fun p _ => p-1)
        · intro p hp
          simp only [mem_Ico] at hp ⊢
          omega
        · intro p hp q hq e
          simp only [mem_Ico] at hp hq
          omega
        · intro k hk
          exact ⟨k+1, by simp only [mem_Ico] at hk ⊢; omega, by omega⟩
        · intro p hp
          rw [Nat.sub_add_cancel (by have := (mem_Ico.mp hp).1; omega)]
      _ ≤ _ := by
        dsimp [f]
        have : 0 ≤ 1/(Y:ℝ) := by positivity
        linarith
  · rw [Ioc_eq_empty_of_le (by omega : Y ≤ T), sum_empty]
    positivity

private lemma boxTotal {T Y : ℕ} (ht : 1 ≤ T) (C : ℝ) (hc : 0 ≤ C)
    (g : ℕ → ℝ) (hg : ∀ p ∈ (Ioc T Y).filter Nat.Prime, g p * (p:ℝ)^2 ≤ C) :
    (∑ p ∈ (Ioc T Y).filter Nat.Prime, g p) * (T:ℝ) ≤ C := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  apply (le_div_iff₀ ht').mp
  calc
    _ ≤ ∑ p ∈ (Ioc T Y).filter Nat.Prime, C * (1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hp' : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
      rw [mul_one_div]
      exact (le_div_iff₀ (by positivity)).mpr (hg p hp)
    _ ≤ ∑ p ∈ Ioc T Y, C * (1/(p:ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ C / (T:ℝ) := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (boxTail ht) hc

theorem small_card {L T Y P : ℕ} (hT : 1000000 ≤ T) (hdef : L = MT.level T)
    (hY : L*Y ≤ P) (hL : 1 ≤ L) (hl : L ≤ P) (x y : ℕ) :
    (∑ p ∈ (Ioc T Y).filter Nat.Prime, ((divBox (rect L x y P P) p).card:ℝ)) * 1024 ≤
      ((rect L x y P P).card:ℝ) := by
  let C : ℝ := (rect L x y P P).card
  have hc : 0 ≤ C := by unfold C; positivity
  have hsum := boxTotal (T := T) (Y := Y) (by omega) (16*C) (by positivity)
    (fun p => ((divBox (rect L x y P P) p).card:ℝ)) (by
      intro p hp
      obtain ⟨hi, hprime⟩ := mem_filter.mp hp
      obtain ⟨ht, hy⟩ := mem_Ioc.mp hi
      have hco : p.Coprime L := by
        rw [hdef]
        exact (MT.level_spec (by omega) hprime).mpr ht
      obtain ⟨a, b, _, _, he⟩ := divBox_rect hco hprime.pos hL P x y
      rw [he]
      have hm := (Nat.mul_le_mul_left L hy).trans hY
      have hL' : (0:ℝ) < L := by exact_mod_cast hL
      apply le_of_mul_le_mul_left _ (pow_pos hL' 2)
      calc
        _ = ((rect (L*p) a b P P).card:ℝ) * ((L*p:ℕ):ℝ)^2 := by push_cast; ring
        _ ≤ 4 * (P:ℝ)^2 := boxUpper hm a b
        _ ≤ 4 * ((2*(L:ℝ))^2 * C) := mul_le_mul_of_nonneg_left (heads_low hL hl x y) (by norm_num)
        _ = _ := by ring)
  have ht' : (1000000:ℝ) ≤ T := by exact_mod_cast hT
  have hs : 0 ≤ ∑ p ∈ (Ioc T Y).filter Nat.Prime, ((divBox (rect L x y P P) p).card:ℝ) :=
    by positivity
  change _ ≤ C
  nlinarith

theorem large_card {L Y P : ℕ} (hY : 1 ≤ Y) (x y : ℕ) :
    (∑ p ∈ (Ioc Y P).filter Nat.Prime, ((divBox (rect L x y P P) p).card:ℝ)) * (Y:ℝ) ≤
      4 * (P:ℝ)^2 := by
  apply boxTotal hY _ (by positivity)
  intro p hp
  have hpP := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hsub : divBox (rect L x y P P) p ⊆ rect p 0 0 P P := by
    intro z hz
    simp only [divBox, rect, seg, mem_filter, mem_product] at hz ⊢
    exact ⟨⟨hz.1.1.1, Nat.modEq_zero_iff_dvd.mpr hz.2.1⟩,
      ⟨hz.1.2.1, Nat.modEq_zero_iff_dvd.mpr hz.2.2⟩⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)).trans
    (boxUpper hpP 0 0)

end OP
