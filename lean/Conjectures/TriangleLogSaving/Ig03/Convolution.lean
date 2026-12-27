import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt

noncomputable section
namespace Swing
open Shape BH04 Finset
open scoped Classical

private def logCoeff (f : AF) : AF :=
  ⟨fun n => f n * Real.log n, by simp⟩

private theorem logCoeff_prod (f g : AF) :
    logCoeff (f*g) = logCoeff f * g + f * logCoeff g := by
  ext n
  change (f*g) n * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, add_apply,
    ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hij
  change i * j = n at he
  have hi : (i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hn (by rw [← he,h,zero_mul]))
  have hj : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hn (by rw [← he,h,mul_zero]))
  change f i * g j * Real.log n =
    f i * Real.log i * g j + f i * (g j * Real.log j)
  rw [← he, Nat.cast_mul, Real.log_mul hi hj]
  ring

private theorem logCoeff_one : logCoeff 1 = 0 := by
  ext n
  change (1:AF) n * Real.log n = 0
  rw [ArithmeticFunction.one_apply]
  split
  · subst n; simp
  · simp

private theorem logCoeff_mu (p : ℕ) :
    logCoeff (muAF p) = Real.log p • (muAF p - 1) := by
  ext n
  change muAF p n * Real.log n = Real.log p * (muAF p n - (1:AF) n)
  by_cases hz : n = 0
  · simp [hz]
  rw [muAF_apply _ _ hz, ArithmeticFunction.one_apply]
  by_cases h : n = 1
  · simp [h]
  rw [ite_eq_right h, ite_eq_right h]
  split
  · subst n; ring
  · ring

private def powTerm (p : ℕ) : AF := Real.log p • (geoAF p - 1)

private theorem logCoeff_mu_term {p : ℕ} (hp : 2 ≤ p) :
    logCoeff (muAF p) = -(powTerm p) * muAF p := by
  rw [logCoeff_mu, powTerm]
  have hn : ∀ a b : AF, (-a) * b = -(a*b) := by intros; ring
  have hs (x : ℝ) (a b : AF) : (x • a) * b = x • (a*b) := by
    ext n
    change ((x • a) * b) n = x * (a*b) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    exact mul_assoc x (a i.1) (b i.2)
  rw [hn, hs, sub_mul, geoAF_mul_muAF hp, one_mul]
  ext n
  change Real.log p * (muAF p n - (1 : AF) n) = -(Real.log p * ((1 : AF) n - muAF p n))
  ring

private theorem logCoeff_geo_term {p : ℕ} (hp : 2 ≤ p) :
    logCoeff (geoAF p) = powTerm p * geoAF p := by
  have h := logCoeff_prod (geoAF p) (muAF p)
  rw [geoAF_mul_muAF hp, logCoeff_one, logCoeff_mu_term hp] at h
  have e : (logCoeff (geoAF p) - powTerm p * geoAF p) * muAF p = 0 := by
    rw [h]
    ring
  have e' := congrArg (fun f : AF => f * geoAF p) e
  rwa [mul_assoc, muAF_mul_geoAF hp, mul_one, zero_mul, sub_eq_zero] at e'

private def signedTerm (p : ℕ) : AF :=
  if p.Prime then -(powTerm p) else powTerm p

private theorem logCoeff_change {p : ℕ} (hp : 2 ≤ p) :
    logCoeff (changeAF p) = signedTerm p * changeAF p := by
  unfold changeAF signedTerm
  split
  · exact logCoeff_mu_term hp
  · exact logCoeff_geo_term hp

private theorem logCoeff_changes (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) :
    logCoeff (changes s) = (∑ p ∈ s, signedTerm p) * changes s := by
  induction s using Finset.induction_on with
  | empty => rw [changes, prod_empty, sum_empty, zero_mul, logCoeff_one]
  | @insert p s hp ih =>
    have he : changes (insert p s) = changeAF p * changes s := prod_insert hp
    rw [he, sum_insert hp, logCoeff_prod, logCoeff_change (h p (mem_insert_self ..)),
      ih (fun i hi => h i (mem_insert_of_mem hi))]
    ring

private theorem power_le {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    p ≤ p^k ∧ k ≤ p^k := by
  constructor
  · simpa using Nat.pow_le_pow_right (show 0 < p by omega) hk
  · exact (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hp k)

private theorem powTerm_apply {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    powTerm p n =
      if ((Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0 := by
  change Real.log p * (geoAF p n - (1 : AF) n) = _
  rw [geoAF_apply, ArithmeticFunction.one_apply]
  by_cases h : n = 1
  · subst n
    have hne : p ≠ 1 := by omega
    simp [hne] <;> rintro ⟨k, hk⟩ <;> simp at hk <;> omega
  have ne : n ≠ 0 := by omega
  have he : (∃ k : ℕ, p^k = n) ↔ ((Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 := by
    rw [gt_iff_lt, card_pos]
    constructor
    · rintro ⟨k,hk⟩
      have hk' : 1 ≤ k := Nat.pos_of_ne_zero (fun hz => h (by rw [← hk,hz,pow_zero]))
      exact ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk', hk ▸ (power_le hp hk').2⟩, hk⟩⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,(mem_filter.mp hk).2⟩
  simp only [ite_eq_right h, and_iff_right ne, he]
  split <;> simp

private theorem terms_apply (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, signedTerm p) n = ∑ p ∈ S, signedTerm p n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [sum_insert hp, sum_insert hp, add_apply, ih]

private theorem terms_move (R : ℕ → Bool) {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    (∑ p ∈ sectionAt R N, signedTerm p) n = move R n := by
  rw [terms_apply, sectionAt, sum_filter]
  have hsmall : Icc 2 n ⊆ Icc 2 N := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp hp).1,(mem_Icc.mp hp).2.trans hN⟩
  rw [← sum_subset hsmall]
  · rw [move, IntegerGenerator.L, IntegerGenerator.L, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have h2 := (mem_Icc.mp hp).1
    by_cases hpr : p.Prime <;> cases hr : R p <;>
      simp [signedTerm, hpr, hr, added, powTerm_apply h2 hn]
    split <;> ring
  · intro p hp hs
    have h2 := (mem_Icc.mp hp).1
    have hem : ¬ ((Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 := by
      intro h
      obtain ⟨k,hk⟩ := card_pos.mp h
      obtain ⟨hk',he⟩ := mem_filter.mp hk
      exact hs (mem_Icc.mpr ⟨h2, he ▸ (power_le h2 (mem_Icc.mp hk').1).1⟩)
    by_cases hv : p.Prime <;> simp [signedTerm, hv, powTerm_apply h2 hn, hem]

private theorem factor_bounds {n N : ℕ} {p : ℕ × ℕ}
    (hn : n ≤ N) (hp : p ∈ n.divisorsAntidiagonal) :
    p.1 ∈ Icc 1 N ∧ p.2 ∈ Icc 1 (N / p.1) := by
  obtain ⟨he, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have ha : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← he,h,zero_mul]))
  have hb : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← he,h,mul_zero]))
  exact ⟨mem_Icc.mpr ⟨ha,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨_,he.symm⟩).trans hn⟩,
    mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm,he];exact hn)⟩⟩

private theorem coeff_move (R : ℕ → Bool) (n : ℕ) :
    quotient R n * Real.log n =
      ∑ p ∈ n.divisorsAntidiagonal, move R p.1 * quotient R p.2 := by
  have he := local_quotient R n
  rw [← he n le_rfl]
  change logCoeff (changes (sectionAt R n)) n = _
  rw [logCoeff_changes _ (fun i hi => (mem_section.mp hi).1), ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hb⟩ := factor_bounds le_rfl hp
  rw [terms_move R (mem_Icc.mp ha).1 (mem_Icc.mp ha).2,
    he _ ((mem_Icc.mp hb).2.trans (Nat.div_le_self _ _))]

private theorem hyperbolic_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ a ∈ n.divisorsAntidiagonal, f a.1 a.2) =
      ∑ p ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / p), f p d := by
  rw [sum_sigma' (Icc 1 N) (fun n => n.divisorsAntidiagonal) (fun _ x => f x.1 x.2),
    sum_sigma' (Icc 1 N) (fun p => Icc 1 (N / p)) f]
  refine sum_bij' (fun a _ => ⟨a.2.1, a.2.2⟩)
    (fun a _ => ⟨a.1 * a.2, (a.1, a.2)⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hn,hp⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr (factor_bounds (mem_Icc.mp hn).2 hp)
  · rintro ⟨p,d⟩ ha
    obtain ⟨hp,hd⟩ := mem_sigma.mp ha
    obtain ⟨hp1,_⟩ := mem_Icc.mp hp
    obtain ⟨hd1,hdN⟩ := mem_Icc.mp hd
    have hpos : 0 < p*d := Nat.mul_pos hp1 hd1
    have hN : p*d ≤ N := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp1).mp hdN
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hN⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  · rintro ⟨n,p,d⟩ ha
    have he : p*d = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
    subst n; rfl
  · intro _ _; rfl
  · intro _ _; rfl

theorem log_convolution (R : ℕ → Bool) (s : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, quotient R n * w s n * Real.log n) =
      ∑ p ∈ Icc 1 N, move R p * w s p * (∑ d ∈ Icc 1 (N / p), quotient R d * w s d) := by
  let f (p d : ℕ) := move R p * w s p * (quotient R d * w s d)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ a ∈ n.divisorsAntidiagonal, f a.1 a.2 := by
      apply sum_congr rfl
      intro n _
      rw [mul_right_comm, coeff_move, sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [← (Nat.mem_divisorsAntidiagonal.mp ha).1]
      unfold f w
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ = ∑ p ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / p), f p d := hyperbolic_sum N f
    _ = _ := by simp only [f,mul_sum]

end Swing
end
