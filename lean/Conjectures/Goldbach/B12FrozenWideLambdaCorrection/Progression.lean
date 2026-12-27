import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Basic
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.TwistedPrefix
import Main

/-!
Uniform mean square of the progression discrepancies. Parseval sums the
unit classes without a loss in the modulus. For the remaining classes the
sum of the discrepancies already suffices, by nonnegativity.
-/

open Finset Filter GoldbachProgression
open scoped ComplexConjugate Topology
noncomputable section
namespace FWL
namespace AP

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem cast_inj {a b : ℕ} (ha : a < q) (hb : b < q) :
    ((a : ZMod q) = (b : ZMod q)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [NeZero q] in
private theorem sum_range_chars (χ : DirichletCharacter ℂ q) (v : ℕ → ℂ) :
    ∑ b ∈ range q, χ (b : ZMod q) * v b =
      ∑ b ∈ units q, χ (b : ZMod q) * v b := by
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb hu
  have hnu : ¬ IsUnit (b : ZMod q) := fun h =>
    hu (mem_filter.mpr ⟨hb, (ZMod.isUnit_iff_coprime b q).mp h⟩)
  rw [χ.map_nonunit hnu, zero_mul]

private theorem char_total (χ : DirichletCharacter ℂ q) :
    ∑ b ∈ units q, χ (b : ZMod q) = ∑ a : ZMod q, χ a := by
  have hh := sum_range_chars χ (fun _ => 1)
  simp only [mul_one] at hh
  rw [← hh]
  refine sum_bij (fun b _ => (b : ZMod q)) (fun b _ => mem_univ _) ?_ ?_ (fun b _ => rfl)
  · intro a ha b hb
    exact (cast_inj (mem_range.mp ha) (mem_range.mp hb)).mp
  · intro a _
    exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩

private theorem weighted_err (x : ℕ) (v : ℕ → ℂ) :
    ∑ b ∈ range q, v b * (err q b x : ℂ) =
       (∑ k ∈ range (x+1), v (k % q) * (Mang k : ℂ)) -
       (∑ b ∈ units q, v b) * ((x : ℂ) / q.totient) := by
  have hq := Nat.pos_of_neZero q
  have hr : range (x+1) = insert 0 (Icc 1 x) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  simp only [err, Complex.ofReal_sub, Complex.ofReal_sum, mul_sub, sum_sub_distrib]
  congr 1
  · rw [hr, sum_insert (by simp), show Mang 0 = 0 from ArithmeticFunction.vonMangoldt.map_zero,
      Complex.ofReal_zero, mul_zero, zero_add]
    simp only [mul_sum, sum_filter, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt k hq))]
  · rw [sum_mul]
    unfold units
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    split_ifs <;> simp

private theorem transform (x : ℕ) (χ : DirichletCharacter ℂ q) :
    ∑ b ∈ units q, χ (b : ZMod q) * (err q b x : ℂ) =
      twistedVonMangoldt χ x - principalMainTerm χ x := by
  classical
  rw [← sum_range_chars χ (fun b => (err q b x : ℂ)), weighted_err, char_total]
  simp only [ZMod.natCast_mod, twistedVonMangoldt, Mang, principalMainTerm]
  by_cases hχ : χ = 1
  · subst χ
    have hp : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_neZero q)).ne'
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, mul_div_cancel₀ _ hp, ite_eq_left rfl]
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, ite_eq_right hχ]

private theorem total_err (x : ℕ) :
    ((∑ b ∈ range q, err q b x : ℝ) : ℂ) =
      twistedVonMangoldt (1 : DirichletCharacter ℂ 1) x - (x : ℂ) := by
  have hp : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_neZero q)).ne'
  have hh := weighted_err (q := q) x (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, units_card, mul_one, mul_div_cancel₀ _ hp] at hh
  rw [Complex.ofReal_sum, hh]
  unfold twistedVonMangoldt
  congr 1
  apply sum_congr rfl
  intro k _
  have hu := (ZMod.isUnit_iff_coprime k 1).mpr (Nat.coprime_one_right k)
  rw [MulChar.one_apply hu, one_mul]
  rfl

private theorem units_err (x : ℕ) :
    ((∑ b ∈ units q, err q b x : ℝ) : ℂ) =
      twistedVonMangoldt (1 : DirichletCharacter ℂ q) x - (x : ℂ) := by
  classical
  rw [Complex.ofReal_sum, ← show principalMainTerm (1 : DirichletCharacter ℂ q) x = (x : ℂ) by
    simp [principalMainTerm], ← transform]
  apply sum_congr rfl
  intro b hb
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime b q).mpr (unit_mem hb).2), one_mul]

omit [NeZero q] in
private theorem char_conj (χ : DirichletCharacter ℂ q) {a : ℕ} (ha : a ∈ units q) :
    conj (χ (a : ZMod q)) = χ ((a : ZMod q)⁻¹) := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr (unit_mem ha).2
  have hn : ‖χ (a : ZMod q)‖ = 1 := χ.unit_norm_eq_one hu.unit
  have hz : χ (a : ZMod q) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  apply mul_left_cancel₀ hz
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one,
    ← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]

private def delta (x : ℕ) (χ : DirichletCharacter ℂ q) :=
  twistedVonMangoldt χ x - principalMainTerm χ x

private theorem invert (x : ℕ) {a : ℕ} (ha : a ∈ units q) :
    ∑ χ : DirichletCharacter ℂ q, conj (χ (a : ZMod q)) * delta x χ =
      (q.totient : ℂ) * (err q a x : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr (unit_mem ha).2
  simp only [delta, ← transform, mul_sum, char_conj _ ha]
  rw [sum_comm]
  rw [sum_eq_single_of_mem a ha]
  · simp only [← mul_assoc, ← sum_mul,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, ite_true]
  · intro b hb hba
    have hne : (a : ZMod q) ≠ (b : ZMod q) := fun h =>
      hba ((cast_inj (unit_mem ha).1 (unit_mem hb).1).mp h).symm
    simp only [← mul_assoc, ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
      ite_eq_right hne, zero_mul]

/-- Parseval on the group of units. The normalization is crucial for summing over moduli. -/
private theorem parseval (x : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, ‖delta x χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ a ∈ units q, (err q a x) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,
          ∑ a ∈ units q, (conj (χ (a : ZMod q)) * delta x χ) * (err q a x : ℂ) := by
      apply sum_congr rfl
      intro χ _
      have hh : delta x χ = ∑ a ∈ units q, χ (a : ZMod q) * (err q a x : ℂ) :=
        (transform x χ).symm
      rw [Complex.sq_norm, ← Complex.mul_conj, congrArg (conj : ℂ → ℂ) hh, map_sum, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [map_mul, Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [← sum_mul, invert x ha, Complex.ofReal_pow]
      ring

private theorem units_le_bound (x : ℕ) {T : ℝ}
    (ht : ∀ χ : DirichletCharacter ℂ q, ‖delta x χ‖ ≤ T) :
    ∑ a ∈ units q, (err q a x) ^ 2 ≤ T ^ 2 := by
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_neZero q))
  apply le_of_mul_le_mul_left _ hp
  rw [← parseval]
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, T ^ 2 :=
      sum_le_sum (fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (ht χ) _)
    _ = _ := by rw [sum_const, card_univ, hcard, nsmul_eq_mul]

/-- Every nonunit error is nonnegative. Their sum is the difference between
the two principal twists at levels 1 and q. -/
private theorem all_le_bound (x : ℕ) {T : ℝ}
    (ht : ∀ χ : DirichletCharacter ℂ q, ‖delta x χ‖ ≤ T)
    (hu : ‖delta x (1 : DirichletCharacter ℂ 1)‖ ≤ T) :
    ∑ a ∈ range q, (err q a x) ^ 2 ≤ 5 * T ^ 2 := by
  classical
  let s := (range q).filter (fun a => ¬ a.Coprime q)
  have hn : ∀ a ∈ s, 0 ≤ err q a x := by
    intro a ha
    rw [err, ite_eq_right (mem_filter.mp ha).2, sub_zero]
    exact sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have he : ((∑ a ∈ s, err q a x : ℝ) : ℂ) =
      delta x (1 : DirichletCharacter ℂ 1) - delta x (1 : DirichletCharacter ℂ q) := by
    have hs : ∑ a ∈ s, err q a x =
        (∑ a ∈ range q, err q a x) - ∑ a ∈ units q, err q a x := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact sum_filter_add_sum_filter_not (range q) (fun a => a.Coprime q) (fun a => err q a x)
    rw [hs, Complex.ofReal_sub, total_err, units_err]
    simp only [delta, principalMainTerm, ite_true]
  have hs : ∑ a ∈ s, err q a x ≤ 2 * T := by
    rw [two_mul]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
    exact (norm_sub_le _ _).trans (add_le_add hu (ht 1))
  rw [← sum_filter_add_sum_filter_not (range q) (fun a => a.Coprime q)]
  refine (add_le_add (units_le_bound x ht) ((sum_sq_le_sq_sum_of_nonneg hn).trans
    (pow_le_pow_left₀ (sum_nonneg hn) hs 2))).trans ?_
  exact le_of_eq (by ring)

private theorem absorb (D : ℝ) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, D * Real.log (n : ℝ) ^ 4 ≤ L n := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 4 / L n) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (4 : ℕ)
      (show (0 : ℝ) < 1 / 100000 by norm_num)).tendsto_div_nhds_zero
    simpa only [L, Real.rpow_natCast, Function.comp_def] using
      hh.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 / D by positivity),
    eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hp : 0 < L n := by
    have : 0 < n := hpos
    unfold L
    positivity
  have hh := (div_lt_iff₀ hp).mp hn
  rw [one_div, ← div_eq_inv_mul] at hh
  exact (mul_comm _ _).trans_le ((lt_div_iff₀ hd).mp hh).le

private theorem uniform_twist :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ (q : ℕ) [NeZero q], q ≤ n → ∀ x : ℕ, x ≤ n → ∀ χ : DirichletCharacter ℂ q,
      ‖delta x χ‖ ≤ C * Real.sqrt (x : ℝ) * (3 * Real.log n) ^ 2 := by
  classical
  obtain ⟨C, hc, ht⟩ := LinnikK3Outside.twistedPrefix LFunction_eq_zero_re
  refine ⟨C + 1, by positivity, ?_⟩
  intro n hn q _ hq x hx χ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 1 ≤ 3 * Real.log n := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith [Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hn']
  by_cases hx2 : 2 ≤ x
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from Nat.pos_of_neZero q)
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hlo : 1 ≤ 2 * (q : ℝ) * x := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hq1) hx1
    have hhi : 2 * (q : ℝ) * x ≤ (n : ℝ) ^ 3 := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) * n * n by ring]
      exact mul_le_mul (mul_le_mul hn' (Nat.cast_le.mpr hq) (Nat.cast_nonneg _) hn0.le)
        (Nat.cast_le.mpr hx) (Nat.cast_nonneg _) (by positivity)
    have hl := Real.log_le_log (zero_lt_one.trans_le hlo) hhi
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    refine (ht q χ x hx2).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) (Real.sqrt_nonneg _))
      (pow_le_pow_left₀ (Real.log_nonneg hlo) hl 2) (sq_nonneg _) (by positivity)
  · rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
    · simp [delta, twistedVonMangoldt, principalMainTerm]
    · have hb : 1 ≤ (C + 1) * (3 * Real.log n) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hlog)
      by_cases hχ : χ = 1
      · simpa [delta, twistedVonMangoldt, principalMainTerm, hχ, sum_range_succ] using hb
      · have hb' := zero_le_one.trans hb
        simpa [delta, twistedVonMangoldt, principalMainTerm, hχ, sum_range_succ] using hb'

end AP

theorem eventually_err :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℕ, 0 < q → q ≤ n → ∀ x : ℕ, x ≤ n →
      ∑ b ∈ Finset.range q, (err q b x)^2 ≤ (x : ℝ) * L n := by
  obtain ⟨C, hc, ht⟩ := AP.uniform_twist
  filter_upwards [eventually_ge_atTop (2 : ℕ), AP.absorb (405 * C ^ 2) (by positivity)]
    with n hn hlog q hq hqn x hxn
  letI : NeZero q := ⟨hq.ne'⟩
  refine (AP.all_le_bound x (ht n hn q hqn x hxn)
    (ht n hn 1 (by omega) x hxn 1)).trans ?_
  calc
    _ = (x : ℝ) * (405 * C ^ 2 * Real.log n ^ 4) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg x)

end FWL
