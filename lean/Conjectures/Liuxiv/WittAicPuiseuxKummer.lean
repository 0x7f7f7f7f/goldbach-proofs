import Mathlib

/- A denominator-wise construction. The normalized principal unit can be powered without changing the grid; only taking the root of the leading monomial enlarges its denominator, from d to at most d*n. The composite valuation is constructed on the whole Hahn field before restriction. -/

noncomputable section
open Classical Finset
namespace PuiseuxHahn

section
open HahnSeries HahnSeries.SummableFamily
variable {A : Type} [Field A] {x y : HahnSeries ℚ A} {d : ℕ}

def Grid (d : ℕ) (f : HahnSeries ℚ A) : Prop :=
  ∀ q : ℚ, f.coeff q ≠ 0 → ∃ z : ℤ, q * d = z

lemma Grid.enlarge (h : Grid d x) (e : ℕ) : Grid (d * e) x := by
  intro q hq
  obtain ⟨z, hz⟩ := h q hq
  exact ⟨z * e, by rw [Nat.cast_mul, ← mul_assoc, hz, Int.cast_mul, Int.cast_natCast]⟩

lemma Grid.add (hx : Grid d x) (hy : Grid d y) : Grid d (x + y) := by
  intro q hq
  exact (support_add_subset x y hq).elim (hx q) (hy q)

lemma Grid.neg (hx : Grid d x) : Grid d (-x) := by
  intro q hq
  apply hx
  simpa [coeff_neg] using hq

lemma Grid.mul (hx : Grid d x) (hy : Grid d y) : Grid d (x * y) := by
  intro q hq
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp (support_mul_subset (x := x) (y := y) hq)
  obtain ⟨u, hu⟩ := hx a ha
  obtain ⟨v, hv⟩ := hy b hb
  exact ⟨u + v, by rw [add_mul, hu, hv, Int.cast_add]⟩

lemma gridSingle (q : ℚ) (a : A) (h : ∃ z : ℤ, q * d = z) :
    Grid d (HahnSeries.single q a) := by
  intro r hr
  by_cases e : r = q
  · rwa [e]
  · simp [e] at hr

lemma gridOne : Grid d (1 : HahnSeries ℚ A) := by
  exact gridSingle 0 1 ⟨0, by simp⟩

lemma Grid.pow (hx : Grid d x) (n : ℕ) : Grid d (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gridOne
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Grid.series (hx : Grid d x) (hp : 0 < x.orderTop) (p : PowerSeries A) :
    Grid d (PowerSeries.heval x p) := by
  intro q hq
  have h : q ∈ (powerSeriesFamily x p).hsum.support := hq
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (support_hsum_subset h)
  apply hx.pow n q
  rw [powerSeriesFamily_of_orderTop_pos hp, mem_support, HahnSeries.coeff_smul] at hn
  exact fun he => hn (by rw [he, smul_zero])
end

section
open HahnSeries HahnSeries.SummableFamily
variable {A : Type} [Field A] {x y : HahnSeries ℚ A} {d : ℕ}

lemma normalise (hx : Grid d x) (hn : x ≠ 0) :
    ∃ u : HahnSeries ℚ A, Grid d u ∧ 0 < u.orderTop ∧
      x = HahnSeries.single x.order x.leadingCoeff * (1 + u) := by
  have hh := leadingCoeff_ne_zero.mpr hn
  let m := HahnSeries.single x.order x.leadingCoeff
  have hm : m ≠ 0 := single_ne_zero hh
  have hmi : Grid d m⁻¹ := by
    unfold m
    rw [inv_single]
    obtain ⟨z, hz⟩ := hx x.order (mt coeff_order_eq_zero.mp hn)
    exact gridSingle _ _ ⟨-z, by rw [neg_mul, hz, Int.cast_neg]⟩
  refine ⟨m⁻¹ * x - 1, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hmi.mul hx).add gridOne.neg
  · apply (orderTop_self_sub_one_pos_iff _).mpr
    unfold m
    rw [inv_single, orderTop_mul, orderTop_single (inv_ne_zero hh),
      ← order_eq_orderTop_of_ne_zero hn, ← WithTop.coe_add,
      neg_add_cancel, WithTop.coe_zero, leadingCoeff_mul, leadingCoeff_of_single,
      inv_mul_cancel₀ hh]
    exact ⟨rfl, rfl⟩
  · rw [add_sub_cancel, ← mul_assoc]
    change x = m * m⁻¹ * x
    rw [mul_inv_cancel₀ hm, one_mul]

variable [CharZero A]

lemma binom_one (A : Type) [Field A] [CharZero A] :
    PowerSeries.binomialSeries A (1 : ℚ) = 1 + PowerSeries.X := by
  simpa using (PowerSeries.binomialSeries_nat (R := ℚ) (A := A) 1)

lemma evalOne (hp : 0 < x.orderTop) :
    PowerSeries.heval x (PowerSeries.binomialSeries A (1 : ℚ)) = 1 + x := by
  rw [binom_one, map_add, map_one, PowerSeries.heval_X _ hp]

lemma Grid.unitInv (hx : Grid d x) (hp : 0 < x.orderTop) : Grid d (1 + x)⁻¹ := by
  let p := PowerSeries.binomialSeries A (-1 : ℚ)
  have hi : (1 + x)⁻¹ = PowerSeries.heval x p := by
    apply inv_eq_of_mul_eq_one_left
    rw [← evalOne hp, ← map_mul]
    unfold p
    rw [← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero, map_one]
  rw [hi]
  exact hx.series hp p

lemma Grid.inv (hx : Grid d x) : Grid d x⁻¹ := by
  by_cases hn : x = 0
  · rw [hn, inv_zero, ← hn]
    exact hx
  obtain ⟨u, hu, hp, he⟩ := normalise hx hn
  obtain ⟨z, hz⟩ := hx x.order (mt coeff_order_eq_zero.mp hn)
  rw [he, mul_inv, inv_single]
  exact (gridSingle _ _ ⟨-z, by rw [neg_mul, hz, Int.cast_neg]⟩).mul (hu.unitInv hp)
end

section
open HahnSeries HahnSeries.SummableFamily
variable {A : Type} [Field A] {x y : HahnSeries ℚ A} {d : ℕ}

variable [CharZero A]

lemma binom_nat_power (r : ℚ) (n : ℕ) :
    (PowerSeries.binomialSeries A r) ^ n = PowerSeries.binomialSeries A (n * r) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, PowerSeries.binomialSeries_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, PowerSeries.binomialSeries_add]

lemma Grid.rootUnit (hx : Grid d x) (hp : 0 < x.orderTop) {n : ℕ} (hn : 0 < n) :
    ∃ y, Grid d y ∧ y ^ n = 1 + x := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  let p := PowerSeries.binomialSeries A ((n : ℚ)⁻¹)
  refine ⟨_, hx.series hp p, ?_⟩
  unfold p
  rw [← map_pow, binom_nat_power, mul_inv_cancel₀ hn', evalOne hp]

lemma Grid.root [IsAlgClosed A] (hx : Grid d x) (h : x ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ y, Grid (d * n) y ∧ y ^ n = x := by
  obtain ⟨u, hu, hp, he⟩ := normalise hx h
  obtain ⟨z, hz⟩ := hx x.order (mt coeff_order_eq_zero.mp h)
  obtain ⟨y, hy, hyv⟩ := hu.rootUnit hp hn
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x.leadingCoeff hn
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hm : Grid (d*n) (HahnSeries.single (x.order / n) a) := by
    refine gridSingle _ _ ⟨z, ?_⟩
    rw [Nat.cast_mul, ← hz]
    field_simp
  refine ⟨_, hm.mul (hy.enlarge n), ?_⟩
  rw [mul_pow, single_pow, ha, hyv, nsmul_eq_mul, mul_div_cancel₀ _ hn']
  exact he.symm

def K (A : Type) [Field A] [CharZero A] : Subfield (HahnSeries ℚ A) := by
  let S : Set (HahnSeries ℚ A) := {x | ∃ d : ℕ, 0 < d ∧ Grid d x}
  have h0 : (0 : HahnSeries ℚ A) ∈ S :=
    ⟨1, Nat.one_pos, by intro q hq; simp at hq⟩
  have h1 : (1 : HahnSeries ℚ A) ∈ S := ⟨1, Nat.one_pos, gridOne⟩
  refine ⟨⟨⟨⟨⟨S, ?_⟩, h1⟩, ?_, h0⟩, ?_⟩, ?_⟩
  · rintro x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩
    exact ⟨d * e, Nat.mul_pos hd he, (hx.enlarge e).mul (by rw [Nat.mul_comm]; exact hy.enlarge d)⟩
  · rintro x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩
    exact ⟨d * e, Nat.mul_pos hd he, (hx.enlarge e).add (by rw [Nat.mul_comm]; exact hy.enlarge d)⟩
  · rintro x ⟨d, hd, hx⟩
    exact ⟨d, hd, hx.neg⟩
  · rintro x ⟨d, hd, hx⟩
    exact ⟨d, hd, hx.inv⟩
end

section
open HahnSeries HahnSeries.SummableFamily
variable {A : Type} [Field A] {x y : HahnSeries ℚ A} {d : ℕ}

def Pull (O : ValuationSubring A) (x : HahnSeries ℚ A) : Prop :=
  (∀ q : ℚ, q < 0 → x.coeff q = 0) ∧ x.coeff 0 ∈ O

variable {O : ValuationSubring A}

lemma good_iff : Pull O x ↔ 0 ≤ x.order ∧ x.coeff 0 ∈ O := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨le_of_not_gt (fun he => ?_), h0⟩
    have hz := coeff_order_eq_zero.mp (h _ he)
    simp [hz] at he
  · rintro ⟨h, h0⟩
    exact ⟨fun _ hq => coeff_eq_zero_of_lt_order (hq.trans_le h), h0⟩

lemma good_pos (h : 0 < x.order) : Pull O x :=
  good_iff.mpr ⟨h.le, by rw [coeff_eq_zero_of_lt_order h]; exact O.zero_mem⟩

lemma good_zero : Pull O 0 := by
  exact ⟨by simp, by simp⟩

lemma Pull.mul (hx : Pull O x) (hy : Pull O y) : Pull O (x * y) := by
  by_cases ex : x = 0
  · rw [ex, zero_mul]
    exact good_zero
  by_cases ey : y = 0
  · rw [ey, mul_zero]
    exact good_zero
  obtain ⟨ha, hb⟩ := good_iff.mp hx
  obtain ⟨hc, hd⟩ := good_iff.mp hy
  rcases ha.eq_or_lt with ea | ea
  · rcases hc.eq_or_lt with ec | ec
    · have eh := coeff_mul_order_add_order x y
      rw [leadingCoeff_eq, leadingCoeff_eq, ← ea, ← ec, add_zero] at eh
      rw [good_iff, eh, order_mul ex ey]
      exact ⟨add_nonneg ha hc, mul_mem hb hd⟩
    · apply good_pos
      rw [order_mul ex ey]
      exact add_pos_of_nonneg_of_pos ha ec
  · apply good_pos
    rw [order_mul ex ey]
    exact add_pos_of_pos_of_nonneg ea hc

lemma valued (O : ValuationSubring A) (x : HahnSeries ℚ A) : Pull O x ∨ Pull O x⁻¹ := by
  by_cases h : x = 0
  · exact .inl (h.symm ▸ good_zero)
  have ho := order_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, order_one] at ho
  rcases lt_trichotomy 0 x.order with ep | e | en
  · exact .inl (good_pos ep)
  · have h1 : (x⁻¹).order = 0 := by linarith
    have hl : (x⁻¹).coeff 0 = (x.coeff 0)⁻¹ := by
      have hl' := leadingCoeff_mul x x⁻¹
      rw [mul_inv_cancel₀ h, leadingCoeff_one, leadingCoeff_eq, leadingCoeff_eq,
        ← e, h1] at hl'
      exact (inv_eq_of_mul_eq_one_right hl'.symm).symm
    rw [good_iff, good_iff, hl, h1, ← e]
    simpa using O.mem_or_inv_mem (x.coeff 0)
  · exact .inr (good_pos (by linarith))
end

section
open HahnSeries HahnSeries.SummableFamily
variable {A : Type} [Field A] {x y : HahnSeries ℚ A} {d : ℕ}

def outer (O : ValuationSubring A) : ValuationSubring (HahnSeries ℚ A) := by
  have h1 : Pull O 1 := good_iff.mpr ⟨by simp, by simp⟩
  refine ⟨⟨⟨⟨⟨{x | Pull O x}, fun {x y} hx hy => Pull.mul hx hy⟩, h1⟩, ?_, good_zero⟩,
    ?_⟩, valued O⟩
  · rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    exact ⟨fun q hq => by rw [coeff_add, hx q hq, hy q hq, add_zero],
      by rw [coeff_add]; exact add_mem ex ey⟩
  · rintro x ⟨hx, ex⟩
    exact ⟨fun q hq => by rw [coeff_neg, hx q hq, neg_zero],
      by rw [coeff_neg]; exact neg_mem ex⟩

lemma fractions {L : Type} [Field L] (R : ValuationSubring L) (x : L) :
    ∃ a b : R, b ≠ 0 ∧ x = a.val / b.val := by
  rcases R.mem_or_inv_mem x with h | h
  · exact ⟨⟨x, h⟩, 1, one_ne_zero, (div_one x).symm⟩
  · by_cases ex : x = 0
    · subst x
      exact ⟨0, 1, one_ne_zero, (div_one _).symm⟩
    · refine ⟨1, ⟨x⁻¹, h⟩, fun e => inv_ne_zero ex (congrArg Subtype.val e), ?_⟩
      change x = 1 / x⁻¹
      rw [one_div, inv_inv]
end

end PuiseuxHahn
end

theorem Conjectures.Liuxiv.WittAicPuiseuxKummer : (∀ (A : Type) [Field A] [IsAlgClosed A] [CharZero A] (O : ValuationSubring A),
  ∃ K : Subfield (HahnSeries ℚ A),
    (∀ f, f ∈ K ↔ ∃ d : ℕ, 0 < d ∧
      ∀ q : ℚ, f.coeff q ≠ 0 → ∃ z : ℤ, q * d = z) ∧
    (∃ R : ValuationSubring K,
      (∀ f : K, f ∈ R ↔ (∀ q : ℚ, q < 0 → f.val.coeff q = 0) ∧ f.val.coeff 0 ∈ O) ∧
      ∀ f : K, ∃ a b : R, b ≠ 0 ∧ f = a.val / b.val) ∧
    ∀ n : ℕ, 0 < n → ∀ f : K, f ≠ 0 → ∃ g : K, g ^ n = f) := by
  intro A _ _ _ O
  let K := PuiseuxHahn.K A
  let R : ValuationSubring K := (PuiseuxHahn.outer O).comap K.subtype
  refine ⟨K, fun _ => Iff.rfl, ⟨R, fun _ => Iff.rfl, PuiseuxHahn.fractions R⟩, ?_⟩
  intro n hn f hf
  have h : f.val ≠ 0 := fun e => hf (Subtype.ext e)
  obtain ⟨d, hd, hx⟩ := (show ∃ d : ℕ, 0 < d ∧ PuiseuxHahn.Grid d f.val from f.property)
  obtain ⟨g, hg, he⟩ := hx.root h hn
  let b : K := ⟨g, d * n, Nat.mul_pos hd hn, hg⟩
  refine ⟨b, Subtype.ext ?_⟩
  change K.subtype (b ^ n) = f.val
  rw [map_pow]
  exact he