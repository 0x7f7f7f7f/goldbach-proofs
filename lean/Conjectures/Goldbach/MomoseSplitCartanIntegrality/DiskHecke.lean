import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DiskHecke in the Goldbach archive (Apache-2.0).

section DiskHeckePoint

/-! Prime Hecke correspondences on the disk, including the ramified origin. -/

noncomputable section

open ColemanLog
open scoped Classical

namespace DiskHecke

variable {ℓ : ℕ} [Fact ℓ.Prime] {p n : ℕ}

def origin (ℓ : ℕ) [Fact ℓ.Prime] : Disk ℓ := ⟨0, by simp⟩

@[simp] theorem origin_val (ℓ : ℕ) [Fact ℓ.Prime] : (origin ℓ).val = 0 := rfl

theorem eq_origin_iff (x : Disk ℓ) : x = origin ℓ ↔ x.val = 0 :=
  Subtype.ext_iff

def rootPoint (x : Disk ℓ) (hn : 0 < n) (w : Polynomial.nthRootsFinset n x.val) : Disk ℓ :=
  ⟨w.val, YapNorm.root_lt_one x.property hn w.property⟩

theorem power_rootPoint (x : Disk ℓ) (hn : 0 < n) (w : Polynomial.nthRootsFinset n x.val) :
    powerPoint (rootPoint x hn w) hn = x :=
  Subtype.ext ((Polynomial.mem_nthRootsFinset hn _).mp w.property)

theorem power_eq_origin (x : Disk ℓ) (hn : 0 < n) :
    powerPoint x hn = origin ℓ ↔ x = origin ℓ := by
  rw [eq_origin_iff, eq_origin_iff]
  change x.val ^ n = 0 ↔ x.val = 0
  exact ⟨eq_zero_of_pow_eq_zero, fun h => by rw [h, zero_pow hn.ne']⟩

theorem rootPoint_injective (x : Disk ℓ) (hn : 0 < n) :
    Function.Injective (rootPoint x hn) := by
  intro u v h
  have he := congrArg (fun z : Disk ℓ => z.val) h
  exact Subtype.ext he

theorem root_sum_single (x y : Disk ℓ) (hn : 0 < n) (m : ℤ) :
    (∑ w : Polynomial.nthRootsFinset n x.val, Finsupp.single y m (rootPoint x hn w)) =
      Finsupp.single (powerPoint y hn) m x := by
  by_cases h : powerPoint y hn = x
  · have hw : y.val ∈ Polynomial.nthRootsFinset n x.val :=
      (Polynomial.mem_nthRootsFinset hn _).mpr (congrArg Subtype.val h)
    let v : Polynomial.nthRootsFinset n x.val := ⟨y.val, hw⟩
    have hv : rootPoint x hn v = y := rfl
    rw [Finset.sum_eq_single v, hv, Finsupp.single_eq_same, h, Finsupp.single_eq_same]
    · intro w _ hwv
      exact Finsupp.single_eq_of_ne' (fun he => hwv
        (rootPoint_injective x hn (he.symm.trans hv.symm)))
    · exact fun hv' => (hv' (Finset.mem_univ v)).elim
  · rw [Finsupp.single_eq_of_ne' h]
    refine Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne' ?_
    intro he
    exact h ((congrArg (fun z => powerPoint z hn) he).trans (power_rootPoint x hn w))

private theorem single_swap (x y : Disk ℓ) (m : ℤ) :
    Finsupp.single x m y = Finsupp.single y m x := by
  by_cases h : x = y
  · rw [h]
  · rw [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne h]

theorem rootDivisor_apply (x y : Disk ℓ) (hn : 0 < n) (hy : y.val ≠ 0) :
    rootDivisor x hn y = Finsupp.single x (1 : ℤ) (powerPoint y hn) := by
  rw [rootDivisor]
  split_ifs with hx
  · have hxy : x ≠ y := fun h => hy ((congrArg Subtype.val h).symm.trans hx)
    have hpow : x ≠ powerPoint y hn := fun h =>
      pow_ne_zero n hy ((congrArg Subtype.val h).symm.trans hx)
    rw [Finsupp.single_eq_of_ne' hxy, Finsupp.single_eq_of_ne' hpow]
  · rw [Finsupp.finsetSum_apply]
    change (∑ w : Polynomial.nthRootsFinset n x.val,
      Finsupp.single (rootPoint x hn w) (1 : ℤ) y) = _
    rw [single_swap x (powerPoint y hn), ← root_sum_single x y hn 1]
    exact Finset.sum_congr rfl fun w _ => single_swap _ _ _

theorem rootDivisor_origin (x : Disk ℓ) (hn : 0 < n) :
    rootDivisor x hn (origin ℓ) = (n : ℤ) * Finsupp.single x (1 : ℤ) (origin ℓ) := by
  by_cases hx : x.val = 0
  · have he := (eq_origin_iff x).mpr hx
    rw [rootDivisor, if_pos hx, he, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
  · rw [rootDivisor, if_neg hx, Finsupp.single_eq_of_ne' (mt (eq_origin_iff x).mp hx),
      mul_zero, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne' ?_
    intro h
    exact Polynomial.ne_zero_of_mem_nthRootsFinset hx w.property (congrArg Subtype.val h)

theorem rootDivisor_one (x : Disk ℓ) :
    rootDivisor x (show 0 < 1 by decide) = Finsupp.single x 1 := by
  ext y
  by_cases hy : y.val = 0
  · rw [(eq_origin_iff y).mpr hy, rootDivisor_origin, Nat.cast_one, one_mul]
  · have h : powerPoint y (show 0 < 1 by decide) = y := Subtype.ext (pow_one _)
    rw [rootDivisor_apply x y _ hy, h]

private def branch (x : Disk ℓ) (N a : ℕ) : Divisor ℓ :=
  if ha : 0 < a then
    if hd : 0 < N / a then rootDivisor (powerPoint x ha) hd else 0
  else 0

private theorem image_sum (p n : ℕ) (x : Disk ℓ) :
    pointImage p n x =
      ∑ a ∈ (n + 1).divisors.filter (fun a => ¬ p ∣ a), branch x (n + 1) a := by
  rw [pointImage]
  refine Eq.trans ?_ (Finset.sum_coe_sort
    ((n + 1).divisors.filter (fun a => ¬ p ∣ a)) (branch x (n + 1)))
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : a.val ∈ (n + 1).divisors.filter (fun a => ¬ p ∣ a) := a.property
  have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  have hp := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
  have hdiv := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd) hp
  rw [branch, dif_pos hp, dif_pos hdiv]

theorem pointImage_prime (hp : p.Prime) (q : Nat.Primes) (x : Disk ℓ) :
    pointImage p (q.val - 1) x = rootDivisor x q.property.pos +
      if q.val = p then 0 else Finsupp.single (powerPoint x q.property.pos) 1 := by
  have h1 : branch x q.val 1 = rootDivisor x q.property.pos := by
    have hx : powerPoint x (show 0 < 1 by decide) = x := Subtype.ext (pow_one _)
    simp only [branch, dif_pos (show 0 < 1 by decide), Nat.div_one,
      dif_pos q.property.pos, hx]
  have hq : branch x q.val q.val = Finsupp.single (powerPoint x q.property.pos) 1 := by
    simp only [branch, dif_pos q.property.pos, Nat.div_self q.property.pos,
      dif_pos (show 0 < 1 by decide), rootDivisor_one]
  rw [image_sum, Nat.sub_add_cancel q.property.pos, q.property.divisors,
    Finset.sum_filter, Finset.sum_pair q.property.ne_one.symm,
    if_pos hp.not_dvd_one, h1, hq]
  by_cases he : q.val = p
  · have hd : p ∣ q.val := (Nat.prime_dvd_prime_iff_eq hp q.property).mpr he.symm
    rw [if_pos he, if_neg (not_not.mpr hd)]
  · rw [if_neg he, if_pos (mt (Nat.prime_dvd_prime_iff_eq hp q.property).mp (Ne.symm he))]

theorem hecke_single (hp : p.Prime) (q : Nat.Primes) (x : Disk ℓ) :
    heckeDivisor p (q.val - 1) (Finsupp.single x 1) = rootDivisor x q.property.pos +
      if q.val = p then 0 else Finsupp.single (powerPoint x q.property.pos) 1 := by
  rw [heckeDivisor, Finsupp.linearCombination_single, one_smul, pointImage_prime hp]

end DiskHecke

end
end DiskHeckePoint

section DiskHeckeCoeff

/-! Coefficients, degree and effectivity of a prime disk correspondence. -/

noncomputable section

open ColemanLog
open scoped Classical

namespace DiskHecke

variable {ℓ : ℕ} [Fact ℓ.Prime] {p : ℕ}

/-- The bad prime retains only the ramified root branch. -/
def multiplier (p : ℕ) (q : Nat.Primes) : ℤ :=
  if q.val = p then (q.val : ℤ) else (q.val : ℤ) + 1

theorem multiplier_nonneg (p : ℕ) (q : Nat.Primes) : 0 ≤ multiplier p q := by
  unfold multiplier
  split <;> positivity

private theorem scale_single (x y : Disk ℓ) (m : ℤ) :
    m * Finsupp.single x (1 : ℤ) y = Finsupp.single x m y := by
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp

theorem hecke_coeff (hp : p.Prime) (q : Nat.Primes) (d : Divisor ℓ)
    (x : Disk ℓ) (hx : x.val ≠ 0) :
    heckeDivisor p (q.val - 1) d x =
      d (powerPoint x q.property.pos) +
        if q.val = p then 0 else
          ∑ w : Polynomial.nthRootsFinset q.val x.val, d (rootPoint x q.property.pos w) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he =>
    rw [map_add, Finsupp.add_apply, hd, he]
    by_cases h : q.val = p
    · simp only [if_pos h, Finsupp.add_apply, add_zero]
    · simp only [if_neg h, Finsupp.add_apply, Finset.sum_add_distrib]
      abel
  | single y m =>
    rw [heckeDivisor, Finsupp.linearCombination_single, pointImage_prime hp,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, rootDivisor_apply _ _ _ hx,
      mul_add, scale_single]
    by_cases h : q.val = p
    · simp only [if_pos h, Finsupp.zero_apply, mul_zero]
    · rw [if_neg h, if_neg h, scale_single, root_sum_single]

theorem hecke_origin (hp : p.Prime) (q : Nat.Primes) (d : Divisor ℓ) :
    heckeDivisor p (q.val - 1) d (origin ℓ) = multiplier p q * d (origin ℓ) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [map_add, Finsupp.add_apply, hd, he, Finsupp.add_apply, mul_add]
  | single x m =>
    rw [heckeDivisor, Finsupp.linearCombination_single, pointImage_prime hp,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, rootDivisor_origin, multiplier]
    by_cases h : q.val = p
    · rw [if_pos h, if_pos h, Finsupp.zero_apply, add_zero, mul_left_comm, scale_single]
    · rw [if_neg h, if_neg h]
      have ht : Finsupp.single (powerPoint x q.property.pos) (1 : ℤ) (origin ℓ) =
          Finsupp.single x (1 : ℤ) (origin ℓ) := by
        simp only [Finsupp.single_apply, power_eq_origin]
      rw [ht, mul_add, mul_left_comm, scale_single, add_mul, one_mul]

theorem hecke_at_zero (hp : p.Prime) (q : Nat.Primes) (d : Divisor ℓ)
    (x : Disk ℓ) (hx : x.val = 0) :
    heckeDivisor p (q.val - 1) d x =
      (if q.val = p then (q.val : ℤ) else (q.val : ℤ) + 1) * d x := by
  rw [(eq_origin_iff x).mpr hx]
  exact hecke_origin hp q d

theorem hecke_nonneg (hp : p.Prime) (q : Nat.Primes) {d : Divisor ℓ} (hd : 0 ≤ d) :
    0 ≤ heckeDivisor p (q.val - 1) d := by
  intro x
  change 0 ≤ heckeDivisor p (q.val - 1) d x
  by_cases hx : x.val = 0
  · rw [(eq_origin_iff x).mpr hx, hecke_origin hp]
    exact mul_nonneg (multiplier_nonneg p q) (hd _)
  · rw [hecke_coeff hp q d x hx]
    refine add_nonneg (hd _) ?_
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => hd _

def degree : Divisor ℓ →+ ℤ := Finsupp.weight (fun _ => (1 : ℤ))

theorem degree_eq_sum (d : Divisor ℓ) : degree d = ∑ x ∈ d.support, d x := by
  simp only [degree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one]

@[simp] theorem degree_single (x : Disk ℓ) (m : ℤ) :
    degree (Finsupp.single x m) = m := by
  rw [degree, Finsupp.weight_single, smul_eq_mul, mul_one]

theorem roots_card {n : ℕ} (hn : 0 < n) {z : ℂ_[ℓ]} (hz : z ≠ 0) :
    (Polynomial.nthRootsFinset n z).card = n := by
  have h := ColemanLog.sum_pow_roots hn hz 0
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, if_pos (dvd_zero n),
    Nat.zero_div] at h
  exact Nat.cast_injective (R := ℂ_[ℓ]) h

theorem degree_rootDivisor (x : Disk ℓ) {n : ℕ} (hn : 0 < n) :
    degree (rootDivisor x hn) = (n : ℤ) := by
  rw [rootDivisor]
  split_ifs with hx
  · exact degree_single _ _
  · rw [map_sum]
    simp only [degree_single, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      roots_card hn hx, nsmul_eq_mul, mul_one]

theorem hecke_degree (hp : p.Prime) (q : Nat.Primes) (d : Divisor ℓ) :
    degree (heckeDivisor p (q.val - 1) d) = multiplier p q * degree d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [map_add, map_add, hd, he, map_add, mul_add]
  | single x m =>
    rw [heckeDivisor, Finsupp.linearCombination_single, pointImage_prime hp,
      map_zsmul, zsmul_eq_mul, Int.cast_id, map_add, degree_rootDivisor, degree_single, multiplier]
    by_cases h : q.val = p
    · rw [if_pos h, if_pos h, map_zero, add_zero, mul_comm]
    · rw [if_neg h, if_neg h, degree_single, mul_comm]

end DiskHecke

end
end DiskHeckeCoeff

section DiskHecke

/-! Support control under any fixed finite Hecke word. -/

noncomputable section

open ColemanLog
open scoped Classical

namespace DiskHecke

variable {ℓ : ℕ} [Fact ℓ.Prime] {p : ℕ} {δ ε : ℝ} {d e : Divisor ℓ}

def small (δ : ℝ) (d : Divisor ℓ) : Prop := ∀ z ∈ d.support, ‖z.val‖ < δ

theorem small.mono (hd : small δ d) (h : δ ≤ ε) : small ε d :=
  fun z hz => (hd z hz).trans_le h

theorem small.vanish (hd : small δ d) (x : Disk ℓ) (hx : δ ≤ ‖x.val‖) : d x = 0 := by
  by_contra hn
  exact (hd x (Finsupp.mem_support_iff.mpr hn)).not_ge hx

theorem small_of_vanish (h : ∀ x : Disk ℓ, δ ≤ ‖x.val‖ → d x = 0) : small δ d := by
  intro x hx
  exact lt_of_not_ge fun hn => (Finsupp.mem_support_iff.mp hx) (h x hn)

theorem small.add (hd : small δ d) (he : small δ e) : small δ (d + e) := by
  refine small_of_vanish fun x hx => ?_
  rw [Finsupp.add_apply, hd.vanish x hx, he.vanish x hx, add_zero]

theorem small.smul (hd : small δ d) (m : ℤ) : small δ (m • d) := by
  refine small_of_vanish fun x hx => ?_
  rw [Finsupp.smul_apply, hd.vanish x hx, smul_zero]

theorem small.sum {ι : Type*} {s : Finset ι} {D : ι → Divisor ℓ}
    (h : ∀ i ∈ s, small δ (D i)) : small δ (∑ i ∈ s, D i) := by
  refine small_of_vanish fun x hx => ?_
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => (h i hi).vanish x hx

theorem small.hecke (hp : p.Prime) (q : Nat.Primes) (hε : 0 < ε)
    (hd : small (ε ^ q.val) d) : small ε (heckeDivisor p (q.val - 1) d) := by
  refine small_of_vanish fun x hx => ?_
  have hpos := hε.trans_le hx
  rw [hecke_coeff hp q d x (norm_pos_iff.mp hpos)]
  have hxq : ε ^ q.val ≤ ‖(powerPoint x q.property.pos).val‖ := by
    change ε ^ q.val ≤ ‖x.val ^ q.val‖
    rw [norm_pow]
    exact pow_le_pow_left₀ hε.le hx _
  rw [hd.vanish _ hxq, zero_add]
  split
  · rfl
  · refine Finset.sum_eq_zero fun w _ => hd.vanish _ ?_
    have hw : ‖w.val‖ ^ q.val = ‖x.val‖ := by
      rw [← norm_pow, (Polynomial.mem_nthRootsFinset q.property.pos _).mp w.property]
    have hlt : ‖w.val‖ ≤ 1 := (rootPoint x q.property.pos w).property.le
    exact (pow_le_of_le_one hε.le (hx.trans x.property.le) q.property.ne_zero).trans
      (hx.trans (hw.ge.trans (pow_le_of_le_one (norm_nonneg _) hlt q.property.ne_zero)))

/-- Same fold order as CuspOperators.onDivisors. -/
def word (p : ℕ) (w : List Nat.Primes) (d : Divisor ℓ) : Divisor ℓ :=
  w.foldr (fun q D => heckeDivisor p (q.val - 1) D) d

def exponent (w : List Nat.Primes) : ℕ := (w.map (fun q => q.val)).prod

theorem small.word (hp : p.Prime) (w : List Nat.Primes) (hε : 0 < ε)
    (hd : small (ε ^ exponent w) d) : small ε (DiskHecke.word p w d) := by
  induction w generalizing ε with
  | nil =>
    simpa only [DiskHecke.word, List.foldr_nil, exponent, List.map_nil,
      List.prod_nil, pow_one] using hd
  | cons q w ih =>
    have ht : small ((ε ^ q.val) ^ exponent w) d := by
      simpa only [exponent, List.map_cons, List.prod_cons, pow_mul] using hd
    exact small.hecke hp q hε (ih (pow_pos hε _) ht)

theorem small_word (hp : p.Prime) (w : List Nat.Primes) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : Divisor ℓ, small δ d →
      small ε (w.foldr (fun q D => heckeDivisor p (q.val - 1) D) d) :=
  ⟨ε ^ exponent w, pow_pos hε _, fun _ hd => small.word hp w hε hd⟩

theorem word_nonneg (hp : p.Prime) (w : List Nat.Primes) (hd : 0 ≤ d) :
    0 ≤ word p w d := by
  induction w with
  | nil => exact hd
  | cons q w ih => exact hecke_nonneg hp q ih

theorem word_degree (hp : p.Prime) (w : List Nat.Primes) (d : Divisor ℓ) :
    degree (word p w d) = (w.map (multiplier p)).prod * degree d := by
  induction w with
  | nil => simp [word]
  | cons q w ih =>
    change degree (heckeDivisor p (q.val - 1) (word p w d)) = _
    rw [hecke_degree hp, ih, List.map_cons, List.prod_cons, mul_assoc]

end DiskHecke

end
end DiskHecke
