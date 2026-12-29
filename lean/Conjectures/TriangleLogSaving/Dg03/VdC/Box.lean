import Conjectures.TriangleLogSaving.Dg03.VdC.Shift
import Conjectures.TriangleLogSaving.Dg03.VdC.Scale

/-!
Intersections of translated boxes keep an interval in the first coordinate.
In that coordinate inclusion–exclusion cancels the common main term of the
flatness estimates.
-/
namespace Dg03.VdC
noncomputable section
open Finset

variable {N : ℕ} {S : Finset Point}

def Box (N : ℕ) (S : Finset Point) : Prop :=
  ∃ (a b : ℤ) (Y : Finset (ℤ × ℤ)), S = Ico a b ×ˢ Y ∧
    Ico a b ⊆ I N ∧ Y ⊆ I N ×ˢ I N

lemma full_box (N : ℕ) : Box N (I N ×ˢ (I N ×ˢ I N)) := by
  have he : Ico (1 : ℤ) ((N : ℤ) + 1) = I N := by
    ext x
    simp only [I, mem_Ico, mem_Icc]
    omega
  exact ⟨1, N + 1, I N ×ˢ I N, by rw [he], he.subset, Subset.rfl⟩

lemma Box.subset (h : Box N S) : S ⊆ I N ×ˢ (I N ×ˢ I N) := by
  obtain ⟨a, b, Y, rfl, hx, hy⟩ := h
  exact product_subset_product hx hy

lemma card_I (N : ℕ) : (I N).card = N := by
  rw [I, Int.card_Icc]
  omega

lemma Box.card (h : Box N S) : S.card ≤ N ^ 3 := by
  refine (card_le_card h.subset).trans_eq ?_
  rw [card_product, card_product, card_I]
  ring

lemma Box.preserved (h : Box N S) (v : Point) : Box N (overlap S v) := by
  obtain ⟨a, b, Y, rfl, hx, hy⟩ := h
  refine ⟨max a (a - v.1), min b (b - v.1), Y.filter (fun y => y + v.2 ∈ Y), ?_, ?_, ?_⟩
  · ext z
    simp only [overlap, mem_filter, mem_product, mem_Ico, Prod.fst_add, Prod.snd_add,
      max_le_iff, lt_min_iff, sub_le_iff_le_add, lt_sub_iff_add_lt]
    tauto
  · intro x hm
    apply hx
    simp only [mem_Ico] at hm ⊢
    omega
  · exact (filter_subset _ _).trans hy

def outer (N : ℕ) : Finset Point :=
  let J := Icc (1 - (N : ℤ)) (2 * (N : ℤ))
  J ×ˢ (J ×ˢ J)

lemma card_outer (N : ℕ) : ((outer N).card : ℝ) = 27 * (N : ℝ)^3 := by
  have hj : (Icc (1 - (N : ℤ)) (2 * (N : ℤ))).card = 3*N := by
    rw [Int.card_Icc]
    omega
  simp only [outer, card_product, hj]
  push_cast
  ring

lemma Box.extended (h : Box N S) {v : Point}
    (h₁ : |v.1| ≤ N) (h₂ : |v.2.1| ≤ N) (h₃ : |v.2.2| ≤ N) :
    ∀ z ∈ S, z - v ∈ outer N := by
  intro z hz
  have hm := h.subset hz
  simp only [I, outer, mem_product, mem_Icc, Prod.fst_sub, Prod.snd_sub] at hm ⊢
  rw [abs_le] at h₁ h₂ h₃
  omega

def centered (ν : ℤ → ℝ) (B : Finset ℤ) (x : ℤ) : ℝ :=
  ∏ b ∈ B, (ν (x + b) - 1)

def Small (N : ℕ) (B : Finset ℤ) : Prop :=
  ∀ b ∈ B, |b| ≤ (scale N : ℤ) ^ B.card

private lemma alternating {B : Finset ℤ} (h : B.Nonempty) :
    (∑ C ∈ B.powerset, (-1 : ℝ) ^ C.card) = 0 := by
  obtain ⟨b,hb⟩ := h
  have hz : (∏ _ ∈ B, ((1 : ℝ) - 1)) = 0 := prod_eq_zero hb (by norm_num)
  rw [prod_sub (fun _ => (1 : ℝ)) (fun _ => 1)] at hz
  simpa only [prod_const_one, mul_one] using hz

private lemma expansion (ν : ℤ → ℝ) {B : Finset ℤ} (h : B.Nonempty)
    (X : Finset ℤ) (n : ℝ) :
    (∑ x ∈ X, centered ν B x) =
      ∑ C ∈ B.powerset, (-1 : ℝ)^C.card *
        ((∑ x ∈ X, ∏ b ∈ B \ C, ν (x + b)) - n) := by
  have hex (x : ℤ) : centered ν B x =
      ∑ C ∈ B.powerset, (-1 : ℝ)^C.card * ∏ b ∈ B \ C, ν (x+b) := by
    simpa only [centered, prod_const_one, mul_one] using
      prod_sub (fun b => ν (x+b)) (fun _ => 1) B
  simp_rw [hex, mul_sub, sum_sub_distrib]
  rw [← sum_mul, alternating h, zero_mul, sub_zero, sum_comm]
  simp_rw [mul_sum]

private lemma centered_interval {ν : ℤ → ℝ} (h : Large N) (hν : Flat N ν)
    {B : Finset ℤ} (hb : B.Nonempty) (hm : B.card ≤ R N ^ 3) (hs : Small N B)
    (a b : ℤ) (hx : Ico a b ⊆ I N) :
    |∑ x ∈ Ico a b, centered ν B x| ≤
      (2 : ℝ)^B.card * ((N : ℝ) / (L N : ℝ)^(R N^5)) := by
  let n := (b - a).toNat
  have hn : n ≤ N := by
    simpa only [Int.card_Ico, card_I] using card_le_card hx
  have hI : Ico a b = Ico a (a + n) := by
    ext x
    simp only [mem_Ico, n]
    omega
  have hr : 4 * (scale N : ℤ)^B.card ≤ (N : ℤ) := by exact_mod_cast h.rad hm
  have hw : 0 < (scale N : ℤ)^B.card := by
    have : 0 < scale N := lt_of_lt_of_le (by decide) h.scale_four
    positivity
  have hR := h.hR
  rw [hI, expansion ν hb _ (n : ℝ)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ B.powerset, (N : ℝ) / (L N : ℝ)^(R N^5) := by
      refine sum_le_sum fun C _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine hν.2 (B \ C) ?_ ?_ ?_ a n hn
      · exact (card_le_card sdiff_subset).trans
          (hm.trans (Nat.pow_le_pow_right (by omega) (by decide)))
      · intro y hy
        have := hs y (sdiff_subset hy)
        omega
      · intro y hy z hz
        have h₁ := abs_le.mp (hs y (sdiff_subset hy))
        have h₂ := abs_le.mp (hs z (sdiff_subset hz))
        omega
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

theorem box_base {ν : ℤ → ℝ} (h : Large N) (hν : Flat N ν) (hs : Box N S)
    {B : Finset ℤ} (hb : B.Nonempty) (hm : B.card ≤ R N ^ 3) (hB : Small N B) :
    |∑ z ∈ S, centered ν B z.1| ≤ bound N B.card := by
  obtain ⟨a, b, Y, rfl, hx, hy⟩ := hs
  have hc : (Y.card : ℝ) ≤ (N : ℝ)^2 := by
    have hc := card_le_card hy
    rw [card_product, card_I, ← sq] at hc
    exact_mod_cast hc
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, abs_mul, Nat.abs_cast]
  rw [mul_comm]
  exact (mul_le_mul (centered_interval h hν hb hm hB a b hx) hc
    (by positivity) (by positivity)).trans (h.base hm)

end
end Dg03.VdC
