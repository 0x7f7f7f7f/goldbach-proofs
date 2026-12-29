import Mathlib
import Conjectures.QuadraticPrimes.LeventCosineOrthogonality

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open Finset Filter

def innerBlock (x : ℕ) : Finset ℕ :=
  Finset.Ioc x (2 * x)

def innerBudget (x : ℕ) : ℝ :=
  (x : ℝ) * Real.log (x : ℝ)

def quadRoots (a q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => q ∣ r ^ 2 + a)

def outerPrimes (x : ℕ) : Finset ℕ :=
  (Finset.Ioc x ((2 * x) ^ 2 + 1)).filter
    (fun p => Nat.Prime p ∧ p ^ 100000 ≤ (2 * x) ^ 132301)

def innerPrimes (x : ℕ) : Finset ℕ :=
  (outerPrimes x).filter (fun p => p ^ 5 ≤ x ^ 6)

def movingWindow (x p : ℕ) : Finset ℕ :=
  (innerBlock x).filter (fun n => p ^ 100000 ≤ n ^ 132301)

def leventAngle (p k : ℕ) (t : ℝ) : ℝ :=
  2 * Real.pi * k * t / p

def leventCoef (a x p k : ℕ) : ℝ :=
  (∑ r ∈ quadRoots a p, ∑ n ∈ movingWindow x p,
    Real.cos (leventAngle p k ((n : ℝ) - r))) / p

def leventFreqs (p : ℕ) (low : Bool) : Finset ℕ :=
  (Finset.Ico 1 p).filter (fun k =>
    if low then min k (p - k) ≤ Nat.sqrt p
    else Nat.sqrt p < min k (p - k))

def leventPart (a x p : ℕ) (low : Bool) : ℝ :=
  (∑ k ∈ leventFreqs p low, leventCoef a x p k) * Real.log (p : ℝ)

def innerLowSum (x : ℕ) : ℝ :=
  ∑ p ∈ innerPrimes x, leventPart 1 x p true

def innerHighSum (x : ℕ) : ℝ :=
  ∑ p ∈ innerPrimes x, leventPart 1 x p false

def quadHitCount (x p : ℕ) : ℕ :=
  ((innerBlock x).filter (fun n => p ∣ n ^ 2 + 1)).card

def innerRawMass (x : ℕ) : ℝ :=
  ∑ p ∈ innerPrimes x, (quadHitCount x p : ℝ) * Real.log (p : ℝ)

def innerMainTerm (x : ℕ) : ℝ :=
  (x : ℝ) * ∑ p ∈ innerPrimes x,
    ((quadRoots 1 p).card : ℝ) * Real.log (p : ℝ) / p

private lemma inner_info {x p : ℕ} (hp : p ∈ innerPrimes x) :
    x < p ∧ p.Prime ∧ p ^ 5 ≤ x ^ 6 := by
  obtain ⟨ho, hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, hpr, _⟩ := Finset.mem_filter.mp ho
  exact ⟨(Finset.mem_Ioc.mp hi).1, hpr, hc⟩

private lemma cutoff_power {x p n : ℕ} (hx : 1 ≤ x)
    (hp : p ^ 5 ≤ x ^ 6) (hn : x ≤ n) :
    p ^ 100000 ≤ n ^ 132301 := by
  have h := Nat.pow_le_pow_left hp 20000
  rw [← pow_mul, ← pow_mul,
    show (5 : ℕ) * 20000 = 100000 by decide,
    show (6 : ℕ) * 20000 = 120000 by decide] at h
  calc
    p ^ 100000 ≤ x ^ 120000 := h
    _ ≤ x ^ 132301 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ n ^ 132301 := Nat.pow_le_pow_left hn _

private lemma cutoff_square {x p : ℕ} (hx : 1 ≤ x)
    (hp : p ^ 5 ≤ x ^ 6) : p ≤ x ^ 2 := by
  apply (Nat.pow_left_strictMono (by decide : (5 : ℕ) ≠ 0)).le_iff_le.mp
  rw [← pow_mul]
  exact hp.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem movingWindow_eq_innerBlock {x p : ℕ} (hx : 1 ≤ x)
    (hp : p ∈ innerPrimes x) :
    movingWindow x p = innerBlock x := by
  unfold movingWindow
  apply Finset.filter_eq_self.mpr
  intro n hn
  exact cutoff_power hx (inner_info hp).2.2
    (Finset.mem_Ioc.mp hn).1.le

theorem innerPrimes_eq_Ioc_filter {x : ℕ} (hx : 2 ≤ x) :
    innerPrimes x =
      (Finset.Ioc x ((2 * x) ^ 2 + 1)).filter
        (fun p => Nat.Prime p ∧ p ^ 5 ≤ x ^ 6) := by
  ext p
  simp only [innerPrimes, outerPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hi, hpr, _⟩, hc⟩
    exact ⟨hi, hpr, hc⟩
  · rintro ⟨hi, hpr, hc⟩
    exact ⟨⟨hi, hpr, cutoff_power (by omega) hc (by omega)⟩, hc⟩

private lemma block_card (x : ℕ) : (innerBlock x).card = x := by
  rw [innerBlock, Nat.card_Ioc]
  omega

private lemma sum_shift (f : ℕ → ℝ) (a b : ℕ) :
    (∑ i ∈ Finset.Ico a b, f (i + 1)) =
      ∑ i ∈ Finset.Ioc a b, f i := by
  rw [Finset.sum_Ico_add', Finset.Ico_add_one_add_one_eq_Ioc]

private def oscillation (x p r k : ℕ) : ℝ :=
  ∑ n ∈ innerBlock x, Real.cos (leventAngle p k ((n : ℝ) - r))

private lemma part_expansion {x p : ℕ} (hx : 1 ≤ x)
    (hp : p ∈ innerPrimes x) (low : Bool) :
    leventPart 1 x p low =
      ((∑ r ∈ quadRoots 1 p, ∑ k ∈ leventFreqs p low,
        oscillation x p r k) / (p : ℝ)) * Real.log p := by
  unfold leventPart leventCoef oscillation
  rw [movingWindow_eq_innerBlock hx hp, ← Finset.sum_div,
    Finset.sum_comm]

private lemma frequency_partition (p : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ leventFreqs p true, f k) +
      (∑ k ∈ leventFreqs p false, f k) =
      ∑ k ∈ Finset.Ico 1 p, f k := by
  simpa only [leventFreqs, ite_true, ite_false, Bool.false_eq_true, not_le] using
    Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p)
      (fun k => min k (p - k) ≤ Nat.sqrt p) f

private lemma nonzero_cos_sum {p r : ℕ} (hp : 0 < p)
    (hr : r < p) (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 p,
      Real.cos (leventAngle p k ((n : ℝ) - r))) =
      (if n % p = r then (p : ℝ) else 0) - 1 := by
  have h := Conjectures.QuadraticPrimes.LeventCosineOrthogonality p n r hp
  change (∑ k ∈ Finset.range p,
    Real.cos (leventAngle p k ((n : ℝ) - r))) =
      (if n % p = r % p then (p : ℝ) else 0) at h
  rw [Finset.sum_range_eq_add_Ico _ hp, Nat.mod_eq_of_lt hr] at h
  have hz : Real.cos (leventAngle p 0 ((n : ℝ) - r)) = 1 := by
    simp [leventAngle]
  rw [hz] at h
  linarith only [h]

private lemma root_indicator {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (∑ r ∈ quadRoots 1 p,
      if n % p = r then (p : ℝ) else 0) =
      if p ∣ n ^ 2 + 1 then (p : ℝ) else 0 := by
  have hm : n % p ∈ quadRoots 1 p ↔ p ∣ n ^ 2 + 1 := by
    rw [quadRoots, Finset.mem_filter, Finset.mem_range,
      and_iff_right (Nat.mod_lt n hp),
      ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_mod]
  rw [Finset.sum_ite_eq]
  simp only [hm]

private lemma root_indicator_sum {p : ℕ} (hp : 0 < p) (x : ℕ) :
    (∑ r ∈ quadRoots 1 p, ∑ n ∈ innerBlock x,
      if n % p = r then (p : ℝ) else 0) =
      (quadHitCount x p : ℝ) * p := by
  rw [Finset.sum_comm]
  simp_rw [root_indicator hp]
  rw [← Finset.sum_filter]
  simp only [quadHitCount, Finset.sum_const, nsmul_eq_mul]

private lemma root_full_sum {p r : ℕ} (hp : 0 < p)
    (hr : r ∈ quadRoots 1 p) (x : ℕ) :
    (∑ k ∈ leventFreqs p true, oscillation x p r k) +
      (∑ k ∈ leventFreqs p false, oscillation x p r k) =
      (∑ n ∈ innerBlock x,
        if n % p = r then (p : ℝ) else 0) - x := by
  have hrp : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  rw [frequency_partition]
  unfold oscillation
  rw [Finset.sum_comm]
  simp_rw [nonzero_cos_sum hp hrp]
  rw [Finset.sum_sub_distrib, Finset.sum_const, block_card,
    nsmul_eq_mul, mul_one]

private lemma part_identity {x p : ℕ} (hx : 1 ≤ x)
    (hp : p ∈ innerPrimes x) :
    leventPart 1 x p true + leventPart 1 x p false =
      (quadHitCount x p : ℝ) * Real.log p -
        (x : ℝ) * (((quadRoots 1 p).card : ℝ) * Real.log p / p) := by
  have hpos := (inner_info hp).2.1.pos
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hs :
      (∑ r ∈ quadRoots 1 p,
        ((∑ k ∈ leventFreqs p true, oscillation x p r k) +
          (∑ k ∈ leventFreqs p false, oscillation x p r k))) =
        ∑ r ∈ quadRoots 1 p,
          ((∑ n ∈ innerBlock x,
            if n % p = r then (p : ℝ) else 0) - x) := by
    exact Finset.sum_congr rfl (fun r hr => root_full_sum hpos hr x)
  rw [part_expansion hx hp true, part_expansion hx hp false,
    ← add_mul, ← add_div, ← Finset.sum_add_distrib, hs,
    Finset.sum_sub_distrib, root_indicator_sum hpos,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [hpR] <;> ring

theorem innerLowSum_add_innerHighSum_eq {x : ℕ} (hx : 1 ≤ x) :
    innerLowSum x + innerHighSum x =
      innerRawMass x - innerMainTerm x := by
  unfold innerLowSum innerHighSum innerRawMass innerMainTerm
  rw [← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p hp => part_identity hx hp)

private lemma root_card_odd {p : ℕ} (hp : p.Prime)
    (ho : p % 2 = 1) :
    (quadRoots 1 p).card = if p % 4 = 1 then 2 else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  haveI hnz : NeZero p := ⟨hp.ne_zero⟩
  have hm (r : ℕ) :
      r ∈ quadRoots 1 p ↔ r < p ∧ (r : ZMod p) ^ 2 = -1 := by
    rw [quadRoots, Finset.mem_filter, Finset.mem_range,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow,
      Nat.cast_one, eq_neg_iff_add_eq_zero]
  by_cases h : p % 4 = 1
  · rw [if_pos h]
    obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ^ 2 = -1 := by
      obtain ⟨z, hz⟩ :=
        (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
      exact ⟨z, by rw [pow_two]; exact hz.symm⟩
    have hv := ZMod.val_lt z
    have hc : (z.val : ZMod p) = z := ZMod.natCast_zmod_val z
    have hvpos : 0 < z.val := by
      by_contra hn
      have he : z.val = 0 := by omega
      have hroot : z.val ∈ quadRoots 1 p :=
        (hm _).mpr ⟨hv, by rw [hc]; exact hz⟩
      have hd : p ∣ 1 := by
        have hd' := (Finset.mem_filter.mp hroot).2
        simpa [he] using hd'
      have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
      have := hp.one_lt
      omega
    have hsub : p - z.val < p := by omega
    have hneg : ((p - z.val : ℕ) : ZMod p) = -z := by
      rw [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub, hc]
    refine Finset.card_eq_two.mpr
      ⟨z.val, p - z.val, by omega, ?_⟩
    ext r
    rw [hm, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hroot⟩
      have he : (r : ZMod p) ^ 2 = z ^ 2 := hroot.trans hz.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
      · left
        have hv' := congrArg ZMod.val he
        rwa [ZMod.val_natCast_of_lt hr] at hv'
      · right
        have he' : (r : ZMod p) = ((p - z.val : ℕ) : ZMod p) :=
          he.trans hneg.symm
        have hv' := congrArg ZMod.val he'
        rwa [ZMod.val_natCast_of_lt hr,
          ZMod.val_natCast_of_lt hsub] at hv'
    · rintro (rfl | rfl)
      · exact ⟨hv, by rw [hc]; exact hz⟩
      · exact ⟨hsub, by rw [hneg, neg_sq, hz]⟩
  · rw [if_neg h]
    have h3 : p % 4 = 3 := by omega
    have he : quadRoots 1 p = ∅ := by
      ext r
      rw [hm]
      constructor
      · rintro ⟨_, hr⟩
        exact False.elim (ZMod.mod_four_ne_three_of_sq_eq_neg_one hr h3)
      · simp
    rw [he, Finset.card_empty]

private lemma inner_odd {x p : ℕ} (hx : 2 ≤ x)
    (hp : p ∈ innerPrimes x) : p % 2 = 1 := by
  obtain ⟨hxp, hpr, _⟩ := inner_info hp
  rcases hpr.eq_two_or_odd with h | h
  · omega
  · exact h

private lemma inner_root_card_le {x p : ℕ} (hx : 2 ≤ x)
    (hp : p ∈ innerPrimes x) :
    ((quadRoots 1 p).card : ℝ) ≤ 2 := by
  rw [root_card_odd (inner_info hp).2.1 (inner_odd hx hp)]
  split <;> norm_num

private lemma high_frequency_pair {p : ℕ} (ho : p % 2 = 1)
    (f : ℕ → ℝ) (hs : ∀ k : ℕ, 0 < k → k < p → f k = f (p - k)) :
    (∑ k ∈ leventFreqs p false, f k) =
      ∑ k ∈ Finset.Ico (Nat.sqrt p + 1) (p / 2 + 1), 2 * f k := by
  have hm (k : ℕ) :
      k ∈ leventFreqs p false ↔
        (1 ≤ k ∧ k < p) ∧ Nat.sqrt p < k ∧ Nat.sqrt p < p - k := by
    simp [leventFreqs, lt_min_iff]
  have hleft :
      (leventFreqs p false).filter (fun k => k ≤ p / 2) =
        Finset.Ico (Nat.sqrt p + 1) (p / 2 + 1) := by
    ext k
    rw [Finset.mem_filter, hm, Finset.mem_Ico]
    omega
  have hright :
      (∑ k ∈ (leventFreqs p false).filter (fun k => ¬ k ≤ p / 2),
        f k) =
        ∑ k ∈ Finset.Ico (Nat.sqrt p + 1) (p / 2 + 1), f k := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, hm] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k hk l hl he
      rw [Finset.mem_filter, hm] at hk hl
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨p - k, ?_, ?_⟩
      · rw [Finset.mem_filter, hm]
        omega
      · omega
    · intro k hk
      rw [Finset.mem_filter, hm] at hk
      exact hs k (by omega) (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not
    (leventFreqs p false) (fun k => k ≤ p / 2) f,
    hright, hleft, ← two_mul, Finset.mul_sum]

private lemma oscillation_symm {p : ℕ} (hp : 0 < p)
    (x r k : ℕ) (_hk : 0 < k) (hkp : k < p) :
    oscillation x p r k = oscillation x p r (p - k) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold oscillation
  refine Finset.sum_congr rfl ?_
  intro n _
  have he :
      leventAngle p (p - k) ((n : ℝ) - r) =
        (((n : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) -
          leventAngle p k ((n : ℝ) - r) := by
    unfold leventAngle
    rw [Nat.cast_sub hkp.le]
    push_cast
    field_simp [hpR] <;> ring
  rw [he, Real.cos_int_mul_two_pi_sub]

private def stepAngle (p k : ℕ) : ℝ :=
  Real.pi * k / p

private def edgeAngle (p a r : ℕ) : ℝ :=
  Real.pi / 2 * ((2 * (a : ℝ) + 1 - 2 * r) / p)

private def edgeWave (p a r k : ℕ) : ℝ :=
  Real.sin (2 * (k : ℝ) * edgeAngle p a r)

private def frequencyWeight (p k : ℕ) : ℝ :=
  (Real.sin (stepAngle p k))⁻¹

private lemma step_sin_lower {p k : ℕ} (hp : 0 < p)
    (hk : 2 * k ≤ p) :
    (k : ℝ) / p ≤ Real.sin (stepAngle p k) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hkR : 2 * (k : ℝ) ≤ p := by exact_mod_cast hk
  have hs := Real.le_sin_mul
    (x := 2 * (k : ℝ) / p) (by positivity)
    ((div_le_one₀ hpR).mpr hkR)
  have he : Real.pi / 2 * (2 * (k : ℝ) / p) =
      stepAngle p k := by
    unfold stepAngle
    ring
  rw [he] at hs
  exact (div_le_div_of_nonneg_right
    (show (k : ℝ) ≤ 2 * k by linarith [Nat.cast_nonneg (α := ℝ) k])
    hpR.le).trans hs

private lemma step_sin_pos {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) (hk2 : 2 * k ≤ p) :
    0 < Real.sin (stepAngle p k) := by
  have h : (0 : ℝ) < (k : ℝ) / p := by positivity
  exact h.trans_le (step_sin_lower hp hk2)

private lemma oscillation_closed {p k : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hk2 : 2 * k ≤ p)
    (x r : ℕ) :
    2 * oscillation x p r k =
      frequencyWeight p k *
        (edgeWave p (2 * x) r k - edgeWave p x r k) := by
  have hs := step_sin_pos hp hk hk2
  have he :
      edgeWave p (2 * x) r k - edgeWave p x r k =
        Real.sin (stepAngle p k) * (2 * oscillation x p r k) := by
    rw [← Finset.sum_Ico_sub (fun a => edgeWave p a r k)
      (show x ≤ 2 * x by omega)]
    unfold oscillation innerBlock
    rw [← sum_shift, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    unfold edgeWave
    rw [Real.sin_sub_sin]
    have hd :
        (2 * (k : ℝ) * edgeAngle p (n + 1) r -
          2 * (k : ℝ) * edgeAngle p n r) / 2 =
          stepAngle p k := by
      unfold edgeAngle stepAngle
      push_cast
      ring
    have ha :
        (2 * (k : ℝ) * edgeAngle p (n + 1) r +
          2 * (k : ℝ) * edgeAngle p n r) / 2 =
          leventAngle p k (((n + 1 : ℕ) : ℝ) - r) := by
      unfold edgeAngle leventAngle
      push_cast
      ring
    rw [hd, ha]
    ring
  unfold frequencyWeight
  rw [he, inv_mul_cancel_left₀ hs.ne']

private lemma wave_partial (t : ℝ) (N : ℕ) :
    |∑ k ∈ Finset.range N, Real.sin (2 * (k : ℝ) * t)| *
      |Real.sin t| ≤ 1 := by
  let F : ℕ → ℝ := fun k => Real.cos (2 * (k : ℝ) * t - t)
  have he :
      (∑ k ∈ Finset.range N, Real.sin (2 * (k : ℝ) * t)) *
        (2 * Real.sin t) = F 0 - F N := by
    rw [Finset.sum_mul, ← Finset.sum_range_sub' F N]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [show Real.sin (2 * (k : ℝ) * t) * (2 * Real.sin t) =
      2 * Real.sin (2 * (k : ℝ) * t) * Real.sin t by ring,
      Real.two_mul_sin_mul_sin]
    unfold F
    push_cast
    ring_nf
  have hb : |F 0 - F N| ≤ 1 + 1 :=
    (abs_sub _ _).trans
      (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  rw [← he, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith only [hb]

private lemma decreasing_abel (f g : ℕ → ℝ)
    {m n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i, m ≤ i → i < n → 0 ≤ f i ∧ f i ≤ A)
    (hd : ∀ i, m ≤ i → i + 1 < n → f (i + 1) ≤ f i)
    (hg : ∀ j, |∑ i ∈ Finset.range j, g i| ≤ B) :
    |∑ i ∈ Finset.Ico m n, f i * g i| ≤ 2 * A * B := by
  by_cases hmn : m < n
  · let G : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, g i
    have he :
        (∑ i ∈ Finset.Ico m n, f i * g i) =
          f (n - 1) * G n - f m * G m -
            ∑ i ∈ Finset.Ico m (n - 1),
              (f (i + 1) - f i) * G (i + 1) := by
      simpa only [smul_eq_mul, G] using
        Finset.sum_Ico_by_parts f g hmn
    have hm := hf m le_rfl hmn
    have hn := hf (n - 1) (by omega) (by omega)
    have hb₁ : |f (n - 1) * G n| ≤ f (n - 1) * B := by
      rw [abs_mul, abs_of_nonneg hn.1]
      exact mul_le_mul_of_nonneg_left (hg n) hn.1
    have hb₂ : |f m * G m| ≤ f m * B := by
      rw [abs_mul, abs_of_nonneg hm.1]
      exact mul_le_mul_of_nonneg_left (hg m) hm.1
    have hv :
        |∑ i ∈ Finset.Ico m (n - 1),
          (f (i + 1) - f i) * G (i + 1)| ≤
          (f m - f (n - 1)) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.Ico m (n - 1),
            (f i - f (i + 1)) * B := by
          refine Finset.sum_le_sum ?_
          intro i hi
          obtain ⟨hmi, hin⟩ := Finset.mem_Ico.mp hi
          have hdi := hd i hmi (by omega)
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hdi), neg_sub]
          exact mul_le_mul_of_nonneg_left (hg (i + 1))
            (sub_nonneg.mpr hdi)
        _ = (f m - f (n - 1)) * B := by
          rw [← Finset.sum_mul]
          have ht :
              (∑ i ∈ Finset.Ico m (n - 1), (f i - f (i + 1))) =
                f m - f (n - 1) := by
            simpa only [neg_sub_neg] using
              Finset.sum_Ico_sub (fun i => -f i)
                (show m ≤ n - 1 by omega)
          rw [ht]
    rw [he]
    calc
      _ ≤ (|f (n - 1) * G n| + |f m * G m|) +
          |∑ i ∈ Finset.Ico m (n - 1),
            (f (i + 1) - f i) * G (i + 1)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (f (n - 1) * B + f m * B) +
          (f m - f (n - 1)) * B :=
        (add_le_add (add_le_add hb₁ hb₂) hv)
      _ = 2 * f m * B := by ring
      _ ≤ 2 * A * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm.2 (by norm_num)) hB
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty,
      abs_zero]
    positivity

private lemma prime_real_power {x p : ℕ} (hp : p ^ 5 ≤ x ^ 6) :
    (p : ℝ) ≤ ((x : ℝ) ^ (3 / 5 : ℝ)) ^ 2 := by
  have h : (p : ℝ) ^ 5 ≤ (x : ℝ) ^ 6 := by exact_mod_cast hp
  apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0)
    (by positivity)
  rw [← pow_mul, ← Real.rpow_mul_natCast (Nat.cast_nonneg x),
    show (3 / 5 : ℝ) * ((2 * 5 : ℕ) : ℝ) =
      ((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact h

private lemma frequency_weight_bound {x p k : ℕ}
    (hp : 0 < p) (hc : p ^ 5 ≤ x ^ 6)
    (hk : Nat.sqrt p < k) (hk2 : 2 * k ≤ p) :
    0 ≤ frequencyWeight p k ∧
      frequencyWeight p k ≤ (x : ℝ) ^ (3 / 5 : ℝ) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hs := step_sin_pos hp hk0 hk2
  have hpk : (p : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (Nat.sqrt_lt'.mp hk).le
  have hpow := prime_real_power hc
  have hb : (p : ℝ) / k ≤ (x : ℝ) ^ (3 / 5 : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, div_le_iff₀ (show (0 : ℝ) < (k : ℝ) ^ 2 by positivity),
      pow_two (p : ℝ)]
    exact mul_le_mul hpow hpk hpR.le (by positivity)
  unfold frequencyWeight
  refine ⟨(inv_pos.mpr hs).le, ?_⟩
  calc
    _ ≤ ((k : ℝ) / p)⁻¹ :=
      inv_anti₀ (div_pos hkR hpR) (step_sin_lower hp hk2)
    _ = (p : ℝ) / k := inv_div (k : ℝ) (p : ℝ)
    _ ≤ _ := hb

private lemma frequency_weight_decreasing {p i : ℕ}
    (hp : 0 < p) (hi : 0 < i) (hi2 : 2 * (i + 1) ≤ p) :
    frequencyWeight p (i + 1) ≤ frequencyWeight p i := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hiR : 2 * ((i + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hi2
  unfold frequencyWeight
  apply inv_anti₀ (step_sin_pos hp hi (by omega))
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have hn : 0 ≤ stepAngle p i := by
      unfold stepAngle
      positivity
    linarith [Real.pi_pos]
  · unfold stepAngle
    apply (div_le_iff₀ hpR).mpr
    linarith only [mul_le_mul_of_nonneg_left hiR Real.pi_pos.le]
  · unfold stepAngle
    apply div_le_div_of_nonneg_right _ hpR.le
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact_mod_cast (show i ≤ i + 1 by omega)

private def shiftedNorm (a : ℕ) (u : ℤ) : ℕ :=
  (2 * (a : ℤ) + 1 + u).natAbs ^ 2 + 4

private def edgeDivisor (a h : ℕ) : ℕ :=
  shiftedNorm a (h : ℤ) * shiftedNorm a (-(h : ℤ))

private def edgeCost (x p a : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 (x ^ 2),
    if p ∣ edgeDivisor a h then (h : ℝ)⁻¹ else 0

private lemma edgeCost_nonneg (x p a : ℕ) :
    0 ≤ edgeCost x p a := by
  unfold edgeCost
  apply Finset.sum_nonneg
  intro h _
  split <;> positivity

private lemma centered_residue {p r : ℕ} (hp : 0 < p)
    (hr : p ∣ r ^ 2 + 1) (a : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ p ∧ p ∣ edgeDivisor a h ∧
      (h : ℝ) / p ≤ |Real.sin (edgeAngle p a r)| := by
  let d : ℤ := 2 * (a : ℤ) + 1 - 2 * r
  let q : ℤ := 2 * (p : ℤ)
  let u : ℤ := d + p
  let j : ℤ := u / q
  let z : ℤ := d - 2 * ((p : ℤ) * j)
  let h : ℕ := z.natAbs
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : 0 < q := by
    unfold q
    positivity
  have hm0 := Int.emod_nonneg u hq.ne'
  have hmq := Int.emod_lt_of_pos u hq
  have he : u % q + 2 * ((p : ℤ) * j) = d + p := by
    calc
      _ = u % q + q * j := by
        unfold q
        ring
      _ = d + p := Int.emod_add_mul_ediv u q
  have hmq' : u % q < 2 * (p : ℤ) := hmq
  have hz : -(p : ℤ) ≤ z ∧ z ≤ (p : ℤ) := by
    dsimp only [z]
    omega
  have hz0 : z ≠ 0 := by
    dsimp only [z, d]
    omega
  have hsg : (h : ℤ) = z ∨ (h : ℤ) = -z := by
    change (z.natAbs : ℤ) = z ∨ (z.natAbs : ℤ) = -z
    rw [Int.natCast_natAbs]
    exact abs_choice z
  have hh1 : 1 ≤ h := by
    rcases hsg with he' | he' <;> omega
  have hhp : h ≤ p := by
    rcases hsg with he' | he' <;> omega
  have hdiv : p ∣ shiftedNorm a (-z) := by
    have hd : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by exact_mod_cast hr
    obtain ⟨b, hb⟩ := hd
    apply Int.natCast_dvd_natCast.mp
    unfold shiftedNorm
    rw [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs,
      Nat.cast_ofNat]
    refine ⟨4 * b + 8 * (r : ℤ) * j + 4 * (p : ℤ) * j ^ 2, ?_⟩
    dsimp only [z, d]
    linear_combination 4 * hb
  have hdD : p ∣ edgeDivisor a h := by
    unfold edgeDivisor
    rcases hsg with he' | he'
    · apply dvd_mul_of_dvd_right _ _
      rw [he']
      exact hdiv
    · apply dvd_mul_of_dvd_left _ _
      rw [he']
      exact hdiv
  refine ⟨h, hh1, hhp, hdD, ?_⟩
  have hhpR : (h : ℝ) ≤ p := by exact_mod_cast hhp
  have hlow := Real.le_sin_mul
    (x := (h : ℝ) / p) (by positivity)
    ((div_le_one₀ hpR).mpr hhpR)
  have hang :
      edgeAngle p a r =
        Real.pi / 2 * ((z : ℝ) / p) + (j : ℝ) * Real.pi := by
    unfold edgeAngle
    dsimp only [z, d]
    push_cast
    field_simp [hpR.ne'] <;> ring
  rw [hang, Real.sin_add_int_mul_pi, abs_mul,
    abs_neg_one_zpow, one_mul]
  rcases hsg with hsg | hsg
  · have hzR : (z : ℝ) = (h : ℝ) := by exact_mod_cast hsg.symm
    rw [hzR]
    exact hlow.trans (le_abs_self _)
  · have hzZ : z = -(h : ℤ) := by omega
    have hzR : (z : ℝ) = -(h : ℝ) := by exact_mod_cast hzZ
    rw [hzR, neg_div, mul_neg, Real.sin_neg, abs_neg]
    exact hlow.trans (le_abs_self _)

private lemma edge_partial_bound {x p r : ℕ} (hx : 1 ≤ x)
    (hp : p ∈ innerPrimes x) (hr : r ∈ quadRoots 1 p)
    (a N : ℕ) :
    |∑ k ∈ Finset.range N, edgeWave p a r k| ≤
      (p : ℝ) * edgeCost x p a := by
  obtain ⟨_, hpr, hc⟩ := inner_info hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hpx := cutoff_square hx hc
  obtain ⟨h, hh1, hhp, hd, hs⟩ :=
    centered_residue hpr.pos (Finset.mem_filter.mp hr).2 a
  have hhR : (0 : ℝ) < h := by
    exact_mod_cast (show 0 < h by omega)
  have hmem : h ∈ Finset.Icc 1 (x ^ 2) :=
    Finset.mem_Icc.mpr ⟨hh1, hhp.trans hpx⟩
  have hcost : (h : ℝ)⁻¹ ≤ edgeCost x p a := by
    have hsingle := Finset.single_le_sum
      (s := Finset.Icc 1 (x ^ 2))
      (f := fun j : ℕ =>
        if p ∣ edgeDivisor a j then (j : ℝ)⁻¹ else 0)
      (fun j _ => by split <;> positivity) hmem
    rw [if_pos hd] at hsingle
    exact hsingle
  have hgeom :
      |∑ k ∈ Finset.range N, edgeWave p a r k| *
        |Real.sin (edgeAngle p a r)| ≤ 1 :=
    wave_partial (edgeAngle p a r) N
  have hmul :
      |∑ k ∈ Finset.range N, edgeWave p a r k| *
        ((h : ℝ) / p) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hgeom
  rw [← mul_div_assoc, div_le_one₀ hpR] at hmul
  calc
    _ ≤ (p : ℝ) / h := (le_div_iff₀ hhR).mpr hmul
    _ = (p : ℝ) * (h : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost hpR.le

private def weightedEdge (p a r : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (Nat.sqrt p + 1) (p / 2 + 1),
    frequencyWeight p k * edgeWave p a r k

private lemma weighted_edge_bound {x p r : ℕ} (hx : 1 ≤ x)
    (hp : p ∈ innerPrimes x) (hr : r ∈ quadRoots 1 p)
    (a : ℕ) :
    |weightedEdge p a r| ≤
      2 * (x : ℝ) ^ (3 / 5 : ℝ) * ((p : ℝ) * edgeCost x p a) := by
  obtain ⟨_, hpr, hc⟩ := inner_info hp
  have hcost := edgeCost_nonneg x p a
  unfold weightedEdge
  apply decreasing_abel (frequencyWeight p) (edgeWave p a r)
    (by positivity) (by positivity)
  · intro k hkl hku
    exact frequency_weight_bound hpr.pos hc (by omega) (by omega)
  · intro k hkl hku
    exact frequency_weight_decreasing hpr.pos (by omega) (by omega)
  · intro N
    exact edge_partial_bound hx hp hr a N

private lemma high_root_identity {x p : ℕ} (hx : 2 ≤ x)
    (hp : p ∈ innerPrimes x) (r : ℕ) :
    (∑ k ∈ leventFreqs p false, oscillation x p r k) =
      weightedEdge p (2 * x) r - weightedEdge p x r := by
  have hpos := (inner_info hp).2.1.pos
  rw [high_frequency_pair (inner_odd hx hp) (oscillation x p r)
    (oscillation_symm hpos x r)]
  unfold weightedEdge
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨hkl, hku⟩ := Finset.mem_Ico.mp hk
  rw [oscillation_closed hpos (by omega : 0 < k)
    (by omega : 2 * k ≤ p) x r, mul_sub]

private lemma high_root_bound {x p r : ℕ} (hx : 2 ≤ x)
    (hp : p ∈ innerPrimes x) (hr : r ∈ quadRoots 1 p) :
    |∑ k ∈ leventFreqs p false, oscillation x p r k| ≤
      2 * (x : ℝ) ^ (3 / 5 : ℝ) * ((p : ℝ) * edgeCost x p (2 * x)) +
      2 * (x : ℝ) ^ (3 / 5 : ℝ) * ((p : ℝ) * edgeCost x p x) := by
  rw [high_root_identity hx hp]
  exact (abs_sub _ _).trans
    (add_le_add (weighted_edge_bound (by omega) hp hr (2 * x))
      (weighted_edge_bound (by omega) hp hr x))

private lemma high_part_bound {x p : ℕ} (hx : 2 ≤ x)
    (hp : p ∈ innerPrimes x) :
    |leventPart 1 x p false| ≤
      4 * (x : ℝ) ^ (3 / 5 : ℝ) *
        (edgeCost x p (2 * x) * Real.log p +
          edgeCost x p x * Real.log p) := by
  have hpr := (inner_info hp).2.1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hlog := hpr.log_pos
  have hc₁ := edgeCost_nonneg x p (2 * x)
  have hc₂ := edgeCost_nonneg x p x
  let B : ℝ :=
    2 * (x : ℝ) ^ (3 / 5 : ℝ) * ((p : ℝ) * edgeCost x p (2 * x)) +
    2 * (x : ℝ) ^ (3 / 5 : ℝ) * ((p : ℝ) * edgeCost x p x)
  have hB : 0 ≤ B := by
    unfold B
    positivity
  have hs :
      |∑ r ∈ quadRoots 1 p, ∑ k ∈ leventFreqs p false,
        oscillation x p r k| ≤ 2 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ quadRoots 1 p, B := by
        refine Finset.sum_le_sum ?_
        intro r hr
        exact high_root_bound hx hp hr
      _ ≤ 2 * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (inner_root_card_le hx hp) hB
  rw [part_expansion (by omega) hp false, abs_mul, abs_div,
    abs_of_pos hpR, abs_of_pos hlog]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs hpR.le) hlog.le).trans ?_
  apply le_of_eq
  unfold B
  field_simp [hpR.ne'] <;> ring

private lemma edgeDivisor_pos (a h : ℕ) : 0 < edgeDivisor a h := by
  unfold edgeDivisor shiftedNorm
  positivity

private lemma shiftedNorm_bound {x a : ℕ} (hx : 8 ≤ x)
    (ha : a ≤ 2 * x) (u : ℤ)
    (hu : -((x ^ 2 : ℕ) : ℤ) ≤ u ∧ u ≤ ((x ^ 2 : ℕ) : ℤ)) :
    shiftedNorm a u ≤ x ^ 6 := by
  have ha' : 2 * a + 1 ≤ x ^ 2 := by
    nlinarith [Nat.mul_le_mul_left x hx]
  have hb : (2 * (a : ℤ) + 1 + u).natAbs ≤ 2 * x ^ 2 := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
    constructor <;> omega
  have hpow := Nat.pow_le_pow_left hb 2
  have hx2 : 5 ≤ x ^ 2 := by
    have ht := Nat.pow_le_pow_left hx 2
    norm_num at ht
    omega
  have hx4 : 4 ≤ x ^ 4 := by
    have ht := Nat.pow_le_pow_left hx 4
    norm_num at ht
    omega
  have hmul := Nat.mul_le_mul_right (x ^ 4) hx2
  unfold shiftedNorm
  nlinarith only [hpow, hx4, hmul]

private lemma edgeDivisor_bound {x a h : ℕ} (hx : 8 ≤ x)
    (ha : a ≤ 2 * x) (hh : h ≤ x ^ 2) :
    edgeDivisor a h ≤ x ^ 12 := by
  have h₁ := shiftedNorm_bound hx ha (h : ℤ) (by constructor <;> omega)
  have h₂ := shiftedNorm_bound hx ha (-(h : ℤ)) (by constructor <;> omega)
  unfold edgeDivisor
  calc
    _ ≤ x ^ 6 * x ^ 6 := Nat.mul_le_mul h₁ h₂
    _ = x ^ 12 := by ring

private lemma divisor_log_sum (x d : ℕ) (hd : 0 < d) :
    (∑ p ∈ (innerPrimes x).filter (fun p => p ∣ d),
      Real.log (p : ℝ)) ≤ Real.log (d : ℝ) := by
  let S := (innerPrimes x).filter (fun p => p ∣ d)
  have hpr (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (inner_info (Finset.mem_filter.mp hp).1).2.1
  have hpos (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < p := by
    exact_mod_cast (hpr p hp).pos
  have hsub : S ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpr p hp, (Finset.mem_filter.mp hp).2, hd.ne'⟩
  have hdvd : (∏ p ∈ S, p) ∣ d :=
    (Finset.prod_dvd_prod_of_subset S d.primeFactors
      (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd d)
  change (∑ p ∈ S, Real.log (p : ℝ)) ≤ _
  rw [← Real.log_prod (s := S) (f := fun p : ℕ => (p : ℝ))
    (fun p hp => (hpos p hp).ne')]
  apply Real.log_le_log (Finset.prod_pos hpos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hd hdvd

private lemma edgeCost_log_sum {x a : ℕ} (hx : 8 ≤ x)
    (ha : a ≤ 2 * x) (hl : 1 ≤ Real.log (x : ℝ)) :
    (∑ p ∈ innerPrimes x, edgeCost x p a * Real.log p) ≤
      36 * (Real.log (x : ℝ)) ^ 2 := by
  have hl0 : 0 ≤ Real.log (x : ℝ) := by linarith
  have hs :
      (∑ p ∈ innerPrimes x, edgeCost x p a * Real.log p) =
        ∑ h ∈ Finset.Icc 1 (x ^ 2), (h : ℝ)⁻¹ *
          ∑ p ∈ (innerPrimes x).filter (fun p => p ∣ edgeDivisor a h),
            Real.log (p : ℝ) := by
    unfold edgeCost
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    split <;> simp
  have hharm : ((harmonic (x ^ 2) : ℚ) : ℝ) ≤
      3 * Real.log (x : ℝ) := by
    have ht := harmonic_le_one_add_log (x ^ 2)
    rw [Nat.cast_pow, Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    linarith
  rw [hs]
  calc
    _ ≤ ∑ h ∈ Finset.Icc 1 (x ^ 2),
        (h : ℝ)⁻¹ * (12 * Real.log (x : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd := edgeDivisor_pos a h
      refine (divisor_log_sum x _ hd).trans ?_
      have hb := edgeDivisor_bound hx ha (Finset.mem_Icc.mp hh).2
      have hbR : (edgeDivisor a h : ℝ) ≤ (x : ℝ) ^ 12 := by
        exact_mod_cast hb
      have ht := Real.log_le_log
        (show (0 : ℝ) < edgeDivisor a h by exact_mod_cast hd) hbR
      rw [Real.log_pow] at ht
      norm_num only [Nat.cast_ofNat] at ht
      exact ht
    _ = ((harmonic (x ^ 2) : ℚ) : ℝ) *
        (12 * Real.log (x : ℝ)) := by
      rw [← Finset.sum_mul]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast]
    _ ≤ (3 * Real.log (x : ℝ)) * (12 * Real.log (x : ℝ)) :=
      mul_le_mul_of_nonneg_right hharm (by positivity)
    _ = 36 * (Real.log (x : ℝ)) ^ 2 := by ring

private lemma eventual_log_lower (A : ℝ) :
    ∃ X : ℕ, ∀ x ≥ X, A ≤ Real.log (x : ℝ) := by
  have hlim := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact Filter.eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop A))

theorem innerHighSum_abs_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ x ≥ X₀,
      |innerHighSum x| ≤
        C * (x : ℝ) ^ (3 / 5 : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
  obtain ⟨N, hN⟩ := eventual_log_lower 1
  refine ⟨288, by norm_num, max N 8, ?_⟩
  intro x hx
  have hx8 : 8 ≤ x := by omega
  have hl := hN x (by omega)
  have h₁ := edgeCost_log_sum hx8 (show 2 * x ≤ 2 * x from le_rfl) hl
  have h₂ := edgeCost_log_sum hx8 (show x ≤ 2 * x by omega) hl
  unfold innerHighSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ innerPrimes x,
        4 * (x : ℝ) ^ (3 / 5 : ℝ) *
          (edgeCost x p (2 * x) * Real.log p +
            edgeCost x p x * Real.log p) := by
      exact Finset.sum_le_sum
        (fun p hp => high_part_bound (by omega) hp)
    _ = 4 * (x : ℝ) ^ (3 / 5 : ℝ) *
        ((∑ p ∈ innerPrimes x, edgeCost x p (2 * x) * Real.log p) +
          (∑ p ∈ innerPrimes x, edgeCost x p x * Real.log p)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 * (x : ℝ) ^ (3 / 5 : ℝ) *
        (36 * (Real.log (x : ℝ)) ^ 2 +
          36 * (Real.log (x : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = 288 * (x : ℝ) ^ (3 / 5 : ℝ) *
        (Real.log (x : ℝ)) ^ 2 := by ring

private def innerTop (x : ℕ) : ℕ :=
  Nat.nthRoot 5 (x ^ 6)

private lemma innerTop_spec (x p : ℕ) :
    p ≤ innerTop x ↔ p ^ 5 ≤ x ^ 6 := by
  unfold innerTop
  exact Nat.le_nthRoot_iff (by decide)

private lemma innerTop_ge {x : ℕ} (hx : 1 ≤ x) :
    x ≤ innerTop x := by
  apply (innerTop_spec x x).mpr
  exact Nat.pow_le_pow_right (by omega) (by decide)

private lemma innerTop_cut (x : ℕ) :
    innerTop x ^ 5 ≤ x ^ 6 :=
  (innerTop_spec x (innerTop x)).mp le_rfl

private lemma innerTop_next (x : ℕ) :
    x ^ 6 < (innerTop x + 1) ^ 5 := by
  unfold innerTop
  exact Nat.lt_pow_nthRoot_add_one (by decide) _

private lemma innerPrimes_top {x : ℕ} (hx : 2 ≤ x) :
    innerPrimes x =
      (Finset.Ioc x (innerTop x)).filter Nat.Prime := by
  rw [innerPrimes_eq_Ioc_filter hx]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hxp, _⟩, hpr, hc⟩
    exact ⟨⟨hxp, (innerTop_spec x p).mpr hc⟩, hpr⟩
  · rintro ⟨⟨hxp, hpy⟩, hpr⟩
    have hc := (innerTop_spec x p).mp hpy
    have hs := cutoff_square (by omega) hc
    have hb : x ^ 2 ≤ (2 * x) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact ⟨⟨hxp, by omega⟩, hpr, hc⟩

private def splitLog (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 4 = 1 then Real.log (p : ℝ) else 0

private def primeMean (n : ℕ) : ℝ :=
  (∑ p ∈ Finset.Ioc 0 n, splitLog p) / (n : ℝ)

private lemma primeMean_tendsto :
    Filter.Tendsto primeMean Filter.atTop
      (nhds (1 / 2 : ℝ)) := by
  have hc : Nat.Coprime 1 4 := by norm_num
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (q := 4) (a := 1) hc
  have ht : Nat.totient 4 = 2 := by decide
  rw [ht] at h
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  change Filter.Tendsto
    (fun n : ℕ => (∑ p ∈ Finset.Ioc 0 n, splitLog p) / (n : ℝ))
    Filter.atTop (nhds (1 / 2 : ℝ))
  simpa only [Function.comp_def, Nat.floor_natCast,
    Finset.sum_filter, splitLog, Nat.ModEq,
    show (1 : ℕ) % 4 = 1 by decide,
    Nat.cast_ofNat, one_div] using h'

private lemma primeMean_eventual (δ : ℝ) (hδ : 0 < δ) :
    ∃ X : ℕ, ∀ n ≥ X, |primeMean n - 1 / 2| ≤ δ := by
  have hev := primeMean_tendsto.eventually
    (Ioo_mem_nhds
      (show (1 / 2 : ℝ) - δ < 1 / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 / 2 + δ by linarith))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X, ?_⟩
  intro n hn
  have ht : (1 / 2 : ℝ) - δ < primeMean n ∧
      primeMean n < 1 / 2 + δ := hX n hn
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

private lemma root_weight_eq {x : ℕ} (hx : 2 ≤ x) :
    (∑ p ∈ innerPrimes x,
      ((quadRoots 1 p).card : ℝ) * Real.log (p : ℝ) / p) =
      2 * ∑ p ∈ Finset.Ioc x (innerTop x),
        splitLog p / (p : ℝ) := by
  rw [innerPrimes_top hx, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hxp := (Finset.mem_Ioc.mp hp).1
  by_cases hpr : p.Prime
  · have ho : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with he | he
      · omega
      · exact he
    rw [if_pos hpr, root_card_odd hpr ho]
    by_cases hm : p % 4 = 1
    · simp [splitLog, hpr, hm, mul_div_assoc]
    · simp [splitLog, hpr, hm]
  · simp [splitLog, hpr]

private lemma primeMean_abel {x y : ℕ} (hx : 1 ≤ x)
    (hxy : x ≤ y) :
    (∑ p ∈ Finset.Ioc x y, splitLog p / (p : ℝ)) =
      primeMean y - primeMean x +
        ∑ n ∈ Finset.Ico x y,
          primeMean n * (((n + 1 : ℕ) : ℝ)⁻¹) := by
  rw [← sum_shift (fun p => splitLog p / (p : ℝ)) x y,
    ← Finset.sum_Ico_sub primeMean hxy,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn0 : 0 < n := by
    have := (Finset.mem_Ico.mp hn).1
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold primeMean
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  field_simp [hnR.ne', hn1.ne'] <;> ring

private lemma reciprocal_interval {x y : ℕ} (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ico x y, (((n + 1 : ℕ) : ℝ)⁻¹)) =
      (harmonic y : ℝ) - (harmonic x : ℝ) := by
  rw [Finset.sum_Ico_eq_sub _ hxy]
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma primeMean_abel_error {X x y : ℕ} {δ : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hX : X ≤ x)
    (hδ : 0 < δ)
    (hmean : ∀ n ≥ X, |primeMean n - 1 / 2| ≤ δ) :
    |2 * (∑ p ∈ Finset.Ioc x y, splitLog p / (p : ℝ)) -
      ((harmonic y : ℝ) - (harmonic x : ℝ))| ≤
        4 * δ + 2 * δ * ((harmonic y : ℝ) - (harmonic x : ℝ)) := by
  have hxmean := abs_le.mp (hmean x hX)
  have hymean := abs_le.mp (hmean y (hX.trans hxy))
  have htail :
      |∑ n ∈ Finset.Ico x y,
        (primeMean n - 1 / 2) * (((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        δ * ((harmonic y : ℝ) - (harmonic x : ℝ)) := by
    rw [← reciprocal_interval hxy, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro n hn
    have hnX := hX.trans (Finset.mem_Ico.mp hn).1
    have hnn : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hmean n hnX) hnn
  have he :
      (∑ n ∈ Finset.Ico x y,
        (primeMean n - 1 / 2) * (((n + 1 : ℕ) : ℝ)⁻¹)) =
        (∑ n ∈ Finset.Ico x y,
          primeMean n * (((n + 1 : ℕ) : ℝ)⁻¹)) -
        (1 / 2 : ℝ) * ((harmonic y : ℝ) - (harmonic x : ℝ)) := by
    rw [← reciprocal_interval hxy, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    ring
  rw [he] at htail
  have ht := abs_le.mp htail
  rw [primeMean_abel hx hxy, abs_le]
  constructor <;>
    linarith only [hxmean.1, hxmean.2, hymean.1, hymean.2,
      ht.1, ht.2, hδ]

private lemma harmonic_interval_estimate {x : ℕ} (hx : 1 ≤ x) :
    (1 / 5 : ℝ) * Real.log x - 1 ≤
      (harmonic (innerTop x) : ℝ) - (harmonic x : ℝ) ∧
    (harmonic (innerTop x) : ℝ) - (harmonic x : ℝ) ≤
      (1 / 5 : ℝ) * Real.log x + 1 := by
  let y := innerTop x
  have hxy : x ≤ y := innerTop_ge hx
  have hxR : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hyR : (0 : ℝ) < y := by
    exact_mod_cast (show 0 < y by omega)
  have hc : (y : ℝ) ^ 5 ≤ (x : ℝ) ^ 6 := by
    exact_mod_cast innerTop_cut x
  have hn : (x : ℝ) ^ 6 ≤ (((y + 1 : ℕ) : ℝ) ^ 5) := by
    exact_mod_cast (innerTop_next x).le
  have hu := Real.log_le_log
    (show 0 < (y : ℝ) ^ 5 by positivity) hc
  have hl := Real.log_le_log
    (show 0 < (x : ℝ) ^ 6 by positivity) hn
  rw [Real.log_pow, Real.log_pow] at hu hl
  norm_num only [Nat.cast_ofNat] at hu hl
  have hlx : Real.log (x : ℝ) ≤ Real.log ((x + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log hxR
    exact_mod_cast (show x ≤ x + 1 by omega)
  have hxlo := log_add_one_le_harmonic x
  have hylo := log_add_one_le_harmonic y
  have hxhi := harmonic_le_one_add_log x
  have hyhi := harmonic_le_one_add_log y
  change (1 / 5 : ℝ) * Real.log x - 1 ≤
      (harmonic y : ℝ) - (harmonic x : ℝ) ∧
    (harmonic y : ℝ) - (harmonic x : ℝ) ≤
      (1 / 5 : ℝ) * Real.log x + 1
  constructor
  · linarith only [hl, hylo, hxhi]
  · linarith only [hu, hlx, hxlo, hyhi]

theorem innerMainTerm_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ x ≥ X₀,
      |innerMainTerm x - (1 / 5 : ℝ) * innerBudget x| ≤
        ε * innerBudget x := by
  have hδ : 0 < ε / 16 := by positivity
  obtain ⟨N, hN⟩ := primeMean_eventual (ε / 16) hδ
  obtain ⟨L, hL⟩ := eventual_log_lower 1
  obtain ⟨M, hM⟩ := eventual_log_lower (2 / ε)
  refine ⟨max N (max L (max M 2)), ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := by omega
  have hx1 : 1 ≤ x := by omega
  have hxy := innerTop_ge hx1
  have hl := hL x (by omega)
  have hm := (div_le_iff₀ hε).mp (hM x (by omega))
  have he := primeMean_abel_error hx1 hxy
    (show N ≤ x by omega) hδ hN
  have he' := abs_le.mp he
  have hh := harmonic_interval_estimate hx1
  have hmul := mul_le_mul_of_nonneg_left hh.2 hε.le
  have hel := mul_le_mul_of_nonneg_left hl hε.le
  have hb :
      |2 * (∑ p ∈ Finset.Ioc x (innerTop x),
        splitLog p / (p : ℝ)) -
          (1 / 5 : ℝ) * Real.log x| ≤ ε * Real.log x := by
    rw [abs_le]
    constructor <;>
      linarith only [he'.1, he'.2, hh.1, hh.2, hmul, hel, hm, hε]
  calc
    _ = |(x : ℝ) *
        (2 * (∑ p ∈ Finset.Ioc x (innerTop x),
          splitLog p / (p : ℝ)) -
            (1 / 5 : ℝ) * Real.log x)| := by
      unfold innerMainTerm innerBudget
      rw [root_weight_eq hx2]
      congr 1
      ring
    _ = (x : ℝ) *
        |2 * (∑ p ∈ Finset.Ioc x (innerTop x),
          splitLog p / (p : ℝ)) -
            (1 / 5 : ℝ) * Real.log x| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x)]
    _ ≤ (x : ℝ) * (ε * Real.log x) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg x)
    _ = ε * innerBudget x := by
      unfold innerBudget
      ring

private lemma high_eventual_small (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ x ≥ X₀,
      |innerHighSum x| ≤ ε * innerBudget x := by
  obtain ⟨C, hC, N, hN⟩ := innerHighSum_abs_bound
  have hsmall := isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 2 / 5 by norm_num)
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hsmall.def (show 0 < ε / C by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N (max M 1), ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by omega
  have hxR : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hl : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx1)
  have hs := hM x (by omega)
  change ‖Real.log (x : ℝ)‖ ≤
    ε / C * ‖(x : ℝ) ^ (2 / 5 : ℝ)‖ at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg hxR.le _)] at hs
  refine (hN x (by omega)).trans ?_
  calc
    _ = (C * (x : ℝ) ^ (3 / 5 : ℝ) * Real.log x) *
        Real.log x := by ring
    _ ≤ (C * (x : ℝ) ^ (3 / 5 : ℝ) * Real.log x) *
        (ε / C * (x : ℝ) ^ (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ε * (((x : ℝ) ^ (3 / 5 : ℝ) *
        (x : ℝ) ^ (2 / 5 : ℝ)) * Real.log x) := by
      field_simp [hC.ne'] <;> ring
    _ = ε * innerBudget x := by
      unfold innerBudget
      rw [← Real.rpow_add hxR,
        show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num,
        Real.rpow_one]

theorem innerLowSum_le_rawMass_sub_fifth (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ x ≥ X₀,
      innerLowSum x ≤ innerRawMass x -
        (1 / 5 : ℝ) * innerBudget x + ε * innerBudget x := by
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨M, hM⟩ := innerMainTerm_asymptotic (ε / 2) hhalf
  obtain ⟨N, hN⟩ := high_eventual_small (ε / 2) hhalf
  refine ⟨max M (max N 1), ?_⟩
  intro x hx
  have hid := innerLowSum_add_innerHighSum_eq
    (show 1 ≤ x by omega)
  have hmain := (abs_le.mp (hM x (by omega))).1
  have hhigh := (abs_le.mp (hN x (by omega))).1
  linarith only [hid, hmain, hhigh]

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
