import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleGoal
-- SPDX-License-Identifier: Apache-2.0

/- Selected estimates from FreeNumerator.Basic, Counting, Block, PrimeSet
and Scale by Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-numerators-lean
revision 10eb0438cc093ea16e70c6c03ead90046f72bcfa.
Adapted to the present argument. Only the divisor and logarithm parts
of Scale are needed. Their existence follows here directly from
Maynard11over21.divisors_rpow_le_rpow. -/
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
open Real

section
variable {X : ℝ} {ι : Type*} {S : Finset ι}
theorem sum_pos_bound {f : ι → ℝ} (h : ∀ i ∈ S, f i ≤ X) :
    ∑ i ∈ S, f i ≤ (S.card : ℝ) * X := by
  simpa using sum_le_card_nsmul S f X h

end
section
variable {ι κ μ : Type*} {s : Finset ι} {t : Finset κ} {U L H : ℝ} {a : ℕ}

theorem count_fibers [DecidableEq κ] (g : ι → κ) (hg : ∀ i ∈ s, g i ∈ t)
    (h : ∀ k ∈ t, ((s.filter (fun i => g i = k)).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ (t.card : ℝ) * L := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := t) (fun i hi => hg i hi),Nat.cast_sum]
  exact sum_pos_bound h

theorem count_fibers_le [DecidableEq κ] (g : ι → κ) (hg : ∀ i ∈ s, g i ∈ t) (ht : (t.card : ℝ) ≤ U)
    (hL : 0 ≤ L) (h : ∀ k ∈ t, ((s.filter (fun i => g i = k)).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ U * L :=
  (count_fibers g hg h).trans (mul_le_mul_of_nonneg_right ht hL)

theorem count_pair {r : Finset (ι × κ)} (hr : ∀ i ∈ r, i.1 ∈ s ∧ i.2 ∈ t)
    (hs : (s.card : ℝ) ≤ U) (ht : (t.card : ℝ) ≤ L) :
    (r.card : ℝ) ≤ U * L := by
  have hh : r ⊆ s ×ˢ t := fun i hi => mem_product.mpr (hr i hi)
  have := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hh)
  rw [card_product,Nat.cast_mul] at this
  exact this.trans (mul_le_mul hs ht (by positivity) ((Nat.cast_nonneg _).trans hs))

theorem count_inj (g : ι → κ) (hg : ∀ i ∈ s, g i ∈ t)
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j)
    (ht : (t.card : ℝ) ≤ U) : (s.card : ℝ) ≤ U :=
  (Nat.cast_le.mpr (card_le_card_of_injOn g (fun i h => hg i h)
    (fun i h j k e => hi i h j k e))).trans ht

theorem count_or (p : ι → Prop) [DecidablePred p]
    (hp : ((s.filter p).card : ℝ) ≤ U) (hq : ((s.filter (fun i => ¬p i)).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ U + L := by
  rw [← card_filter_add_card_filter_not (s := s) p, Nat.cast_add]
  exact add_le_add hp hq

theorem card_le_image_pair {s : Finset ι} {t : Finset κ} {u : Finset μ}
    (g : ι → κ) (f : ι → μ) (hg : ∀ i ∈ s, g i ∈ t) (hf : ∀ i ∈ s, f i ∈ u)
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j → i = j)
    (ht : (t.card : ℝ) ≤ U) (hu : (u.card : ℝ) ≤ L) : (s.card : ℝ) ≤ U * L :=
  count_inj (fun i => (g i, f i)) (t := t ×ˢ u) (fun i h => mem_product.mpr ⟨hg i h,hf i h⟩)
    (fun i h j k e => hi i h j k (Prod.mk.inj e).1 (Prod.mk.inj e).2)
    (count_pair (fun _ h => mem_product.mp h) ht hu)

def signs (n : ℤ) := (n.natAbs.divisors.image (fun i : ℕ => (i : ℤ))) ∪
  (n.natAbs.divisors.image fun i : ℕ => -(i : ℤ))

lemma mem_signs {r n : ℤ} (hn : n ≠ 0) : r ∈ signs n ↔ r ∣ n := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    · exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hi)
    · exact neg_dvd.mpr (Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hi))
  · intro h
    have hh := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h,Int.natAbs_ne_zero.mpr hn⟩
    rcases Int.natAbs_eq r with e | e
    · exact mem_union_left _ (mem_image.mpr ⟨_,hh,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hh,e.symm⟩)

lemma card_signs {n : ℤ} (ht : (n.natAbs.divisors.card : ℝ) ≤ L) :
    ((signs n).card : ℝ) ≤ 2 * L := by
  unfold signs
  have h := (card_union_le (n.natAbs.divisors.image fun i : ℕ => (i:ℤ))
    (n.natAbs.divisors.image fun i : ℕ => -(i:ℤ))).trans (Nat.add_le_add card_image_le card_image_le)
  rw [two_mul]
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add]; exact add_le_add ht ht)

end
section
variable {X Y L ε : ℝ} {a b k : ℕ}

/-- A common *finite* allowance for the elementary losses in §§4–10.
The exponent 256 is only a height bound on the auxiliary integers. -/
structure Scale (X L : ℝ) : Prop where
  base : 2 ≤ X
  large : 2^20 ≤ L
  log : Real.log X ≤ L
  tau : ∀ {a : ℕ}, (a : ℝ) ≤ X^256 → (a.divisors.card : ℝ) ≤ L

namespace Scale

theorem one (h : Scale X L) : 1 ≤ L := le_trans (by norm_num) h.large
theorem pos (h : Scale X L) : 0 < L := zero_lt_one.trans_le h.one
theorem xpos (h : Scale X L) : 0 < X := lt_of_lt_of_le (by norm_num) h.base
theorem xone (h : Scale X L) : 1 ≤ X := le_trans (by norm_num) h.base

theorem divisors (h : Scale X L) (ha : (a : ℝ) ≤ X) :
    (a.divisors.card : ℝ) ≤ L :=
  h.tau (ha.trans (le_self_pow₀ h.xone (by decide)))


theorem increase (h : Scale X L) (hl : L ≤ Y) : Scale X Y :=
  ⟨h.base,h.large.trans hl,h.log.trans hl,fun {_} ha => (h.tau ha).trans hl⟩

theorem exists_mul (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → Scale X (C * X ^ ε) := by
  obtain ⟨B,hb,ht⟩ := Conjectures.Goldbach.Maynard11over21.divisors_rpow_le_rpow
    (by norm_num : (0:ℝ) ≤ 1) (show 0 < ε/256 by positivity)
  let C := max (max (2^20 : ℝ) B) ε⁻¹
  have hC : 2^20 ≤ C := (le_max_left ..).trans (le_max_left ..)
  refine ⟨C,le_trans (by norm_num) hC,fun X hx => ?_⟩
  have hx1 : 1 ≤ X := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have h0 : 0 < C := by linarith
  have h1 : C ≤ C * X^ε := le_mul_of_one_le_right h0.le (Real.one_le_rpow hx1 he.le)
  refine ⟨hx,hC.trans h1,?_,?_⟩
  · refine (Real.log_le_rpow_div hx0.le he).trans ?_
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · intro a ha
    by_cases h : a = 0
    · simp only [h,Nat.divisors_zero,card_empty,Nat.cast_zero]; positivity
    have hh := ht a (Nat.pos_of_ne_zero h)
    rw [Real.rpow_one] at hh
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) ha (show 0 ≤ ε/256 by positivity)
    rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le,
      show (↑(256:ℕ):ℝ)*(ε/256) = ε by norm_num;ring] at hle
    exact hh.trans (mul_le_mul ((le_max_right _ B).trans (le_max_left ..)) hle
      (by positivity) h0.le)

end Scale
end

structure Amplifier (P : Finset ℕ) (H U : ℝ) : Prop where
  hu : 1 ≤ H ∧ H ≤ U
  prime : ∀ u ∈ P, u.Prime
  large : ∀ u ∈ P, H < (u:ℝ)
  small : ∀ u ∈ P, (u:ℝ) ≤ 64*U


namespace Amp
variable {H U : ℝ}
open Chebyshev

def pool (U : ℝ) := Nat.primesLE ⌊64*U⌋₊ \ Nat.primesLE ⌊U⌋₊

lemma pool_amp (hh : 1 ≤ H) (hu : H ≤ U) : Amplifier (pool U) H U := by
  have hp := zero_le_one.trans (hh.trans hu)
  refine ⟨⟨hh,hu⟩,fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1,?_,?_⟩
  · intro u hm
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
    apply lt_of_le_of_lt hu
    exact lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr
      ⟨Nat.le_floor h,Nat.prime_of_mem_primesLE hm⟩)
  · intro u hm
    exact (Nat.le_floor_iff (by positivity)).mp <|
      Nat.le_of_mem_primesLE (mem_sdiff.mp hm).1

lemma upper_pi (hu : 1 < U) : (⌊U⌋₊.primeCounting:ℝ) * log U ≤ 8*U := by
  have hp : 0 < U := zero_lt_one.trans hu
  have hl := log_pos hu
  have hh := pi_le_log4_mul_div hu
  rw [log_sqrt hp.le,div_div_eq_mul_div] at hh
  have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hs : log U ≤ 2*√U := by
    have := log_le_sub_one_of_pos (show 0 < √U by positivity)
    rw [log_sqrt hp.le] at this
    linarith
  refine (mul_le_mul_of_nonneg_right hh hl.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  nlinarith [mul_le_mul_of_nonneg_right h4 hp.le,
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg U),sq_sqrt hp.le]

lemma lower_pi (hu : 64 ≤ U) :
    12*U ≤ (⌊64*U⌋₊.primeCounting:ℝ) * log U := by
  have hp : 1 < U := by linarith
  have hu' := zero_lt_one.trans hp
  have hn : (63:ℝ)*U ≤ ⌊64*U⌋₊ := by linarith [Nat.lt_floor_add_one (64*U)]
  have hn' : 4 ≤ ⌊64*U⌋₊ := by exact_mod_cast (by linarith : (4:ℝ) ≤ ⌊64*U⌋₊)
  have he := pi_ge_of_four_le hn'
  have hl : 0 < log (⌊64*U⌋₊:ℝ) := log_pos (by linarith)
  have hu2 : log (⌊64*U⌋₊:ℝ) ≤ 2*log U := by
    rw [← Nat.cast_ofNat (n := 2),← log_pow]
    exact log_le_log (by linarith) ((Nat.floor_le (by positivity)).trans (by nlinarith))
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at h; linarith
  have hf := (div_le_iff₀ hl).mp he
  nlinarith [mul_le_mul_of_nonneg_left hu2
    (Nat.cast_nonneg (α := ℝ) ⌊64*U⌋₊.primeCounting),
    mul_le_mul hn h2 (by norm_num) (Nat.cast_nonneg _)]

theorem pool_card (hu : 64 ≤ U) : 4*U ≤ ((pool U).card:ℝ) * log U := by
  have hs : Nat.primesLE ⌊U⌋₊ ⊆ Nat.primesLE ⌊64*U⌋₊ := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by linarith)),hp⟩
  rw [pool,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  linarith [upper_pi (show 1 < U by linarith),lower_pi hu]


end Amp
end FreeNumerator
