import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Box

/- Cover by common prime divisors, using the character and heads_low of
   allezgavin's Sun24ExceptionalSet11Part16 and the count bounds from Box. -/
open Finset S24
open scoped Classical
namespace OP

private lemma coverMass (m : ℕ) : mass m ≤ (m.divisors.card:ℝ) := by
  calc
    mass m ≤ ∑ _d ∈ m.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      unfold chi
      split_ifs <;> norm_num
    _ = _ := by simp

private lemma coverSplit {B : Finset Head} {T Y P : ℕ} (f : Head → ℝ)
    (hf : ∀ z ∈ B, 0 ≤ f z ∧ (0 < f z → ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ P ∧
      p ∣ z.1 ∧ p ∣ z.2)) :
    (∑ z ∈ B, f z) ≤
      (∑ p ∈ (Ioc T Y).filter Nat.Prime, ∑ z ∈ divBox B p, f z) +
      (∑ p ∈ (Ioc Y P).filter Nat.Prime, ∑ z ∈ divBox B p, f z) := by
  unfold divBox
  simp only [sum_filter (s := B)]
  rw [sum_comm, sum_comm (s := (Ioc Y P).filter Nat.Prime), ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨hn, hw⟩ := hf z hz
  let g (p : ℕ) := if p ∣ z.1 ∧ p ∣ z.2 then f z else 0
  have hg (p : ℕ) : 0 ≤ g p := by dsimp [g]; split <;> simp [hn]
  have hs (s : Finset ℕ) : 0 ≤ ∑ p ∈ s, g p := sum_nonneg fun p _ => hg p
  change f z ≤ (∑ p ∈ (Ioc T Y).filter Nat.Prime, g p) +
    (∑ p ∈ (Ioc Y P).filter Nat.Prime, g p)
  by_cases h : 0 < f z
  · obtain ⟨p, hp, ht, hP, hd, he⟩ := hw h
    have eq : g p = f z := ite_eq_left ⟨hd, he⟩
    rw [← eq]
    by_cases hy : p ≤ Y
    · exact le_add_of_le_of_nonneg
        (single_le_sum (fun q _ => hg q) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, hy⟩, hp⟩)) (hs _)
    · exact le_add_of_nonneg_of_le (hs _)
        (single_le_sum (fun q _ => hg q) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hy, hP⟩, hp⟩))
  · exact (le_of_not_gt h).trans (add_nonneg (hs _) (hs _))

private lemma coverBudget {L P Y : ℕ} {u C D : ℝ} (hL : 1 ≤ L) (hu : 0 < u)
    (hd : D * (Y:ℝ) ≤ 4 * (P:ℝ)^2) (hc : (P:ℝ)^2 ≤ (2 * (L:ℝ))^2 * C) :
    D * (u * Y / (64 * (L:ℝ)^2)) ≤ u * C / 4 := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ = u * (D * Y) := by ring
    _ ≤ u * (4 * (P:ℝ)^2) := mul_le_mul_of_nonneg_left hd hu.le
    _ ≤ u * (4 * ((2 * (L:ℝ))^2 * C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num)) hu.le
    _ = _ := by ring

theorem cover {P L T Y n r x y : ℕ} {u : ℝ}
    (hL : 1 ≤ L) (hY : 1 ≤ Y) (hly : L*Y ≤ P) (htop : n ≤ top P) (hu : 0 < u)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ top P → (m.divisors.card:ℝ) ≤ u * Y / (64 * (L:ℝ)^2))
    (hchart : ∀ z ∈ rect L x y P P, goodHead P L n r z ∧ 0 ≤ amount r n z ∧
      (0 < amount r n z → ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ P ∧ p ∣ z.1 ∧ p ∣ z.2)) :
    (∑ z ∈ rect L x y P P, amount r n z) ≤
    (∑ p ∈ (Ioc T Y).filter Nat.Prime, ∑ z ∈ divBox (rect L x y P P) p, amount r n z)
     + (u * ((rect L x y P P).card:ℝ)) / 4
    := by
  have hl : L ≤ P := (Nat.le_mul_of_pos_right L hY).trans hly
  apply (coverSplit (T := T) (Y := Y) (P := P) (amount r n)
    (fun z hz => (hchart z hz).2)).trans
  apply add_le_add_right
  calc
    _ ≤ ∑ p ∈ (Ioc Y P).filter Nat.Prime,
        ((divBox (rect L x y P P) p).card:ℝ) * (u * Y / (64 * (L:ℝ)^2)) := by
      apply sum_le_sum
      intro p _
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro z hz
      have hg := (hchart z (mem_filter.mp hz).1).1
      apply (coverMass _).trans
      exact hτ _ hg.2.2.2.2.1
        (((Nat.div_le_self _ r).trans (Nat.sub_le _ _)).trans htop)
    _ ≤ _ := by
      rw [← sum_mul]
      exact coverBudget hL hu (large_card hY x y) (heads_low hL hl x y)

end OP
