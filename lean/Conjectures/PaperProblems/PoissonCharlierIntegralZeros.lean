import Mathlib

/-!
# The integer-zero question for monic Poisson–Charlier polynomials

Rachid Ait-Haddou posed the question and gave the positive examples in
https://arxiv.org/pdf/1804.09972v2 (Theorem 4.2 and Remark 4.2).
See also https://doi.org/10.1007/s10915-021-01582-0 .
We answer the question including the polynomial extension to all real means.

The proof combines a prime-by-prime restriction on parameters, a matching
of roots with residue labels, and comparison of paired eigenvalues of two
symmetric maps with the same spectrum. The trace rules out all higher
orders at positive mean. The low orders and nonpositive means are treated
separately. We count multiplicities throughout.
-/

noncomputable section

namespace PCIntegral

def charlier (q n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q+1), (-t)^(q-j) * (q.choose j : ℝ) * n.descFactorial j

open Polynomial Finset

section
variable {R : Type*} [CommRing R]

def charlierPoly (a : R) (q : ℕ) : R[X] :=
  ∑ j ∈ range (q+1), C (a^(q-j) * (q.choose j : R)) * descPochhammer R j

theorem charlierPoly_map {S : Type*} [CommRing S] (f : R →+* S) (a : R) (q : ℕ) :
    (charlierPoly a q).map f = charlierPoly (f a) q := by
  simp [charlierPoly, Polynomial.map_sum]

theorem charlierPoly_zero (q : ℕ) :
    charlierPoly (0 : R) q = descPochhammer R q := by
  rw [charlierPoly, sum_range_succ]
  rw [sum_eq_zero]
  · simp
  · intro j hj
    simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj))]

theorem charlierPoly_monic [IsDomain R] (a : R) (q : ℕ) :
    (charlierPoly a q).Monic ∧ (charlierPoly a q).natDegree = q := by
  cases q with
  | zero => simp [charlierPoly]
  | succ q =>
    rw [charlierPoly, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one, one_mul]
    have hd : (∑ j ∈ range (q+1), C (a^(q+1-j) * ((q+1).choose j : R)) *
        descPochhammer R j).natDegree < (descPochhammer R (q+1)).natDegree := by
      rw [descPochhammer_natDegree, Nat.lt_succ_iff]
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))
    exact ⟨(monic_descPochhammer R _).add_of_right (degree_lt_degree hd),
      (natDegree_add_eq_right_of_natDegree_lt hd).trans (descPochhammer_natDegree R _)⟩

/-- Raising the degree uses the translation operator on the falling factorials. -/
theorem charlierPoly_succ (a : R) (q : ℕ) :
    charlierPoly a (q+1) =
      X * (charlierPoly a q).comp (X-1) + C a * charlierPoly a q := by
  let f : ℕ → R[X] := fun j => C (a^(q-j) * (q.choose j : R)) * descPochhammer R j
  have hf : f (q+1) = 0 := by simp [f]
  have hA : C a * (∑ j ∈ range (q+1), f j) =
      (∑ j ∈ range (q+1), C a * f (j+1)) + C a * f 0 := by
    rw [← sum_range_succ' (fun j => C a * f j) (q+1), sum_range_succ _ (q+1), hf, mul_zero, add_zero, Finset.mul_sum]
  rw [charlierPoly, sum_range_succ']
  change _ = X * (∑ j ∈ range (q+1), f j).comp (X-1) + C a * ∑ j ∈ range (q+1), f j
  rw [hA, Polynomial.sum_comp, Finset.mul_sum, ← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hx : a^(q-j) * (q.choose (j+1) : R) =
        a * (a^(q-(j+1)) * (q.choose (j+1) : R)) := by
      by_cases h : j < q
      · rw [show q-j = q-(j+1)+1 by omega, pow_succ', mul_assoc]
      · simp [Nat.choose_eq_zero_of_lt (show q < j+1 by omega)]
    simp only [f, Nat.choose_succ_succ', Nat.succ_sub_succ_eq_sub, Nat.cast_add, mul_add,
      hx, map_add, map_mul, add_mul, mul_comp, C_comp, descPochhammer_succ_left]
    ring
  · simp [f, pow_succ']

theorem charlierPoly_eval_zero (a : R) (q : ℕ) : (charlierPoly a q).eval 0 = a^q := by
  induction q with
  | zero => simp [charlierPoly]
  | succ q ih => simp [charlierPoly_succ, ih, pow_succ']

end

private theorem factor_real {q : ℕ} {t : ℝ} (r : Fin q → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier q (r i) t = 0) :
    charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ)) := by
  have hi : Function.Injective (fun i => (r i : ℝ)) := Nat.cast_injective.comp hr
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (charlierPoly_monic _ _).1
  · apply Finset.prod_dvd_of_coprime (fun i _ j _ h => pairwise_coprime_X_sub_C hi h)
    intro i _
    rw [dvd_iff_isRoot, IsRoot.def]
    simpa [charlierPoly, eval_finsetSum, descPochhammer_eval_eq_descFactorial, charlier] using hz i
  · rw [(charlierPoly_monic (-t) q).2, natDegree_finsetProd_X_sub_C_eq_card,
      card_univ, Fintype.card_fin]

theorem charlier_factor {q t : ℕ} (r : Fin q → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier q (r i) (t : ℝ) = 0) (R : Type*) [CommRing R] :
    charlierPoly (-(t : R)) q = ∏ i, (X - C (r i : R)) := by
  have h : charlierPoly (-(t : ℤ)) q = ∏ i, (X - C (r i : ℤ)) := by
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa only [charlierPoly_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      map_neg, map_natCast, Polynomial.map_natCast] using factor_real r hr hz
  simpa only [charlierPoly_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    map_neg, map_natCast, Polynomial.map_natCast] using congrArg (Polynomial.map (Int.castRingHom R)) h

private theorem integer_param {q m : ℕ} (hq : 0 < q) (r : Fin q → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier q (r i) ((m : ℝ)/q) = 0) : q ∣ m := by
  have h := congrArg (Polynomial.eval 0) (factor_real r hr hz)
  rw [charlierPoly_eval_zero, neg_pow, eval_prod] at h
  simp only [eval_sub, eval_X, eval_C, zero_sub, prod_neg, card_univ, Fintype.card_fin] at h
  have hh := mul_left_cancel₀ (pow_ne_zero q (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))) h
  rw [div_pow, div_eq_iff (by positivity), mul_comm] at hh
  refine (Nat.pow_dvd_pow_iff hq.ne').mp ⟨∏ i, r i, ?_⟩
  exact_mod_cast hh

section
variable {p : ℕ} [Fact p.Prime]

private theorem charlier_prime (a : ZMod p) :
    charlierPoly a p = C (a^p) + descPochhammer (ZMod p) p := by
  have hp : p.Prime := Fact.out
  rw [charlierPoly, sum_range_succ]
  congr 1
  · rw [sum_eq_single 0]
    · simp
    · intro j hj hj0
      have hd : (p.choose j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        (hp.dvd_choose_self hj0 (mem_range.mp hj))
      simp [hd]
    · simp [hp.pos]
  · simp

private theorem charlier_prime_shift (a : ZMod p) :
    (charlierPoly a p).comp (X-1) = charlierPoly a p := by
  have hp : p.Prime := Fact.out
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have h0 : (n : (ZMod (n+1))[X]) + 1 = 0 := by
    rw [← Nat.cast_add_one, ← C_eq_natCast, ZMod.natCast_self, map_zero]
  rw [charlier_prime, add_comp, C_comp, descPochhammer_succ_comp_X_sub_one,
    h0, zero_smul, sub_zero]

/-- In characteristic p, the degree-p factor is invariant under translation by 1. -/
theorem charlier_prime_dvd (a : ZMod p) {q : ℕ} (hq : p ≤ q) :
    charlierPoly a p ∣ charlierPoly a q := by
  induction q, hq using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih =>
    obtain ⟨f,hf⟩ := ih
    rw [charlierPoly_succ, hf, mul_comp, charlier_prime_shift]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private theorem charlier_reduction {t q : ℕ} (hpq : p ≤ q)
    (hs : (charlierPoly (-(t : ZMod p)) q).Splits) : p ∣ t := by
  have hp : p.Prime := Fact.out
  have hp' := hs.of_dvd (charlierPoly_monic _ _).1.ne_zero (charlier_prime_dvd _ hpq)
  have hd : (charlierPoly (-(t : ZMod p)) p).degree ≠ 0 := by
    intro e
    have hh := natDegree_eq_zero_iff_degree_le_zero.mpr e.le
    rw [(charlierPoly_monic _ _).2] at hh
    exact hp.ne_zero hh
  obtain ⟨x,hx⟩ := hp'.exists_eval_eq_zero hd
  have he : (descPochhammer (ZMod p) p).eval x = 0 := by
    simpa only [ZMod.natCast_zmod_val] using
      descPochhammer_eval_natCast_of_lt (R := ZMod p) (ZMod.val_lt x)
  rw [charlier_prime, eval_add, eval_C, he, add_zero] at hx
  exact (ZMod.natCast_eq_zero_iff t p).mp (neg_eq_zero.mp (eq_zero_of_pow_eq_zero hx))

end

theorem integral_prime {q m : ℕ} (hq : 3 ≤ q) (hm : 0 < m)
    (r : Fin q → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier q (r i) ((m : ℝ)/q) = 0) :
    ∃ t : ℕ, 0 < t ∧ m = t*q ∧ ∀ p : ℕ, p.Prime → p ≤ q → p ∣ t := by
  have hq' : 0 < q := by omega
  obtain ⟨t, ht⟩ := integer_param hq' r hr hz
  refine ⟨t, Nat.pos_of_ne_zero (fun h => hm.ne' (by simp [ht,h])), ht.trans (mul_comm _ _), ?_⟩
  have hz' : ∀ i, charlier q (r i) (t : ℝ) = 0 := by
    simpa only [ht, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0)] using hz
  intro p hp hpq
  let _ : Fact p.Prime := ⟨hp⟩
  apply charlier_reduction hpq
  rw [charlier_factor r hr hz']
  exact Splits.prod (fun _ _ => Splits.X_sub_C _)

theorem charlierPoly_recurrence {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    charlierPoly a (n+2) = (X + C a - ((n+1 : ℕ) : R[X])) * charlierPoly a (n+1) +
      ((n+1 : ℕ) : R[X]) * C a * charlierPoly a n := by
  induction n with
  | zero =>
    have h0 : charlierPoly a 0 = 1 := by simp [charlierPoly]
    simp [charlierPoly_succ, h0]
    ring
  | succ n ih =>
    rw [charlierPoly_succ a (n+2)]
    refine (congrArg (fun f : R[X] => X * f.comp (X-1) + C a * f) ih).trans ?_
    rw [charlierPoly_succ a (n+1), charlierPoly_succ a n]
    simp only [add_comp, sub_comp, mul_comp, X_comp, C_comp, natCast_comp, one_comp,
      Nat.cast_succ]
    ring

theorem charlierPoly_eval (q k : ℕ) (t : ℝ) :
    (charlierPoly (-t) q).eval (k : ℝ) = charlier q k t := by
  simp [charlierPoly, charlier, eval_finsetSum, descPochhammer_eval_eq_descFactorial]

theorem charlier_recurrence (n k : ℕ) (t : ℝ) :
    charlier (n+2) k t = ((k:ℝ) - t - ((n+1:ℕ):ℝ)) * charlier (n+1) k t -
      ((n+1:ℕ):ℝ) * t * charlier n k t := by
  rw [← charlierPoly_eval, charlierPoly_recurrence]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_natCast, charlierPoly_eval]
  ring

private def cWr (t x : ℝ) (q : ℕ) : ℝ :=
  (derivative (charlierPoly (-t) (q+1))).eval x * (charlierPoly (-t) q).eval x -
    (derivative (charlierPoly (-t) q)).eval x * (charlierPoly (-t) (q+1)).eval x

private theorem cWr_pos (q : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < cWr t x q := by
  induction q with
  | zero =>
    have h0 : charlierPoly (-t) 0 = 1 := by simp [charlierPoly]
    simp [cWr, charlierPoly_succ, h0]
  | succ n ih =>
    have recu : cWr t x (n+1) = (charlierPoly (-t) (n+1)).eval x ^ 2 +
        ((n+1:ℕ) : ℝ) * t * cWr t x n := by
      unfold cWr
      rw [charlierPoly_recurrence]
      simp [derivative_mul]
      ring
    rw [recu]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by positivity) ht) ih)

theorem charlier_simple (q : ℕ) {t x : ℝ} (ht : 0 < t)
    (hx : (charlierPoly (-t) q).eval x = 0) :
    (derivative (charlierPoly (-t) q)).eval x ≠ 0 := by
  intro hd
  have h := cWr_pos q ht x
  simp [cWr, hx, hd] at h

theorem charlier_injective_real {q : ℕ} {t : ℝ} (ht : 0 < t) (r : Fin q → ℝ)
    (he : charlierPoly (-t) q = ∏ i, (X - C (r i))) : Function.Injective r := by
  intro i j hij
  by_contra hne
  have hx : (charlierPoly (-t) q).eval (r i) = 0 := by
    rw [he, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  apply charlier_simple q ht hx
  rw [he, derivative_prod_finset, eval_finsetSum]
  apply sum_eq_zero
  intro a _
  rw [eval_mul, eval_prod]
  apply mul_eq_zero_of_left
  by_cases ha : i = a
  · exact prod_eq_zero (mem_erase.mpr ⟨ha ▸ Ne.symm hne, mem_univ j⟩) (by simp [hij])
  · exact prod_eq_zero (mem_erase.mpr ⟨ha, mem_univ i⟩) (by simp)

theorem charlier_injective {q : ℕ} {t : ℝ} (ht : 0 < t) (r : Fin q → ℕ)
    (he : charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ))) : Function.Injective r := by
  intro i j e
  exact charlier_injective_real ht (fun a => r a) he (congrArg Nat.cast e)

theorem charlier_root_pos (q : ℕ) {t x : ℝ} (ht : 0 < t)
    (hx : (charlierPoly (-t) q).eval x = 0) : 0 < x := by
  by_contra! h
  rcases h.eq_or_lt with h0 | hneg
  · rw [h0, charlierPoly_eval_zero] at hx
    exact pow_ne_zero q (neg_ne_zero.mpr ht.ne') hx
  have hpos : 0 < (-1:ℝ)^q * (charlierPoly (-t) q).eval x := by
    rw [charlierPoly, eval_finsetSum, Finset.mul_sum]
    refine sum_pos (fun j hj => ?_) (nonempty_range_iff.mpr (by omega))
    have hjq := Nat.le_of_lt_succ (mem_range.mp hj)
    have hsign : (-1:ℝ)^q * (-t)^(q-j) = t^(q-j) * (-1)^j := by
      rw [show (-1:ℝ)^q = (-1)^(q-j)*(-1)^j by rw [← pow_add, Nat.sub_add_cancel hjq],
        mul_right_comm, ← mul_pow, neg_mul_neg, one_mul]
    rw [eval_mul, eval_C, ← mul_assoc, ← mul_assoc, hsign]
    have hp := ascPochhammer_pos j (-x) (neg_pos.mpr hneg)
    rw [ascPochhammer_eval_neg_eq_descPochhammer] at hp
    have hz := mul_pos (mul_pos (pow_pos ht (q-j))
      (show 0 < (q.choose j : ℝ) by exact_mod_cast Nat.choose_pos hjq)) hp
    convert hz using 1
    ring
  simp [hx] at hpos

end PCIntegral

namespace PCIntegral
open Polynomial Finset

theorem charlier_split_zero (q : ℕ) :
    ∃ r : Fin q → ℤ, charlierPoly (-(0:ℝ)) q = ∏ i, (X - C (r i : ℝ)) := by
  refine ⟨fun i => (i.val : ℤ), ?_⟩
  rw [neg_zero, charlierPoly_zero]
  simp only [Int.cast_natCast, C_eq_natCast]
  rw [Fin.prod_univ_eq_prod_range (fun i => X - (i : ℝ[X]))]
  induction q with
  | zero => simp
  | succ q ih => rw [descPochhammer_succ_right, prod_range_succ, ih]

theorem charlier_split_one (t : ℝ) :
    (∃ r : Fin 1 → ℤ, charlierPoly (-t) 1 = ∏ i, (X - C (r i : ℝ))) ↔
      ∃ z : ℤ, t = z := by
  have h1 : charlierPoly (-t) 1 = X - C t := by
    simp [charlierPoly, sum_range_succ, sub_eq_add_neg, add_comm]
  simp only [h1, Fin.prod_univ_one, sub_right_inj, C_inj]
  exact ⟨fun ⟨r,h⟩ => ⟨r 0,h⟩, fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩

private theorem ordered_pair {t : ℝ} (ht : 0 < t) {x y : ℤ} (hxy : x ≤ y)
    (h : (X - C t)^2 - X = (X - C (x : ℝ)) * (X - C (y : ℝ))) :
    ∃ m : ℕ, 0 < m ∧ t = (m : ℝ)*(m+1) := by
  have he (z : ℝ) : (z-t)^2-z = (z-x)*(z-y) := by
    simpa using congrArg (eval z) h
  have hx : ((x:ℝ)-t)^2 = x := by linarith [he x]
  have hs : (y:ℝ)-x-1 = 2*(t-x) := by linarith [he 0, he 1]
  have hp : (y-x-1)^2 = 2*(2*x) := by
    have e : ((y:ℝ)-x-1)^2 = 2*(2*x) := by rw [hs]; nlinarith
    exact_mod_cast e
  obtain ⟨m,hm⟩ := Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ (y-x-1)^2 from ⟨_,hp⟩)
  have hn : (m.toNat : ℝ) = t-x := by
    have e : (y:ℝ)-x-1 = 2*m := by exact_mod_cast hm
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    linarith
  have heq : t = (m.toNat : ℝ)*(m.toNat+1) := by rw [hn]; nlinarith
  exact ⟨m.toNat, Nat.pos_of_ne_zero (by intro h0; simp [h0] at heq; exact ht.ne' heq), heq⟩

theorem charlier_split_two {t : ℝ} (ht : 0 < t) :
    (∃ r : Fin 2 → ℤ, charlierPoly (-t) 2 = ∏ i, (X - C (r i : ℝ))) ↔
      ∃ m : ℕ, 0 < m ∧ t = (m : ℝ)*(m+1) := by
  have h2 : charlierPoly (-t) 2 = (X - C t)^2 - X := by
    rw [charlierPoly_recurrence 0, charlierPoly_succ _ 0]
    simp [show charlierPoly (-t) 0 = 1 by simp [charlierPoly]]
    ring
  simp only [h2, Fin.prod_univ_two]
  constructor
  · rintro ⟨r,h⟩
    rcases le_total (r 0) (r 1) with hle | hle
    · exact ordered_pair ht hle h
    · exact ordered_pair ht hle (h.trans (mul_comm _ _))
  · rintro ⟨m,_,rfl⟩
    refine ⟨![(m:ℤ)^2,((m:ℤ)+1)^2], ?_⟩
    simp
    ring

end PCIntegral

namespace PCIntegral
open Polynomial Finset

namespace Lifting

theorem desc_prod {R : Type*} [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ i ∈ range n, (X - C (i : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, ih, prod_range_succ, C_eq_natCast]

theorem trace_coeff (n t : ℕ) :
    (charlierPoly (-(t : ℤ)) (n+1)).coeff n =
      - ((n+1 : ℕ) : ℤ) * t - ∑ i ∈ range (n+1), (i : ℤ) := by
  have hd := prod_X_sub_C_coeff_card_pred (range (n+1)) (fun i => (i : ℤ)) (by simp)
  rw [card_range,Nat.add_sub_cancel,← desc_prod] at hd
  have hlead : (descPochhammer ℤ n).coeff n = 1 := by
    simpa using (monic_descPochhammer ℤ n).coeff_natDegree
  rw [charlierPoly,finsetSum_coeff,sum_range_succ,
    sum_eq_single_of_mem n (mem_range.mpr n.lt_succ_self)]
  · simp only [coeff_C_mul,hd,hlead,Nat.choose_succ_self_right,Nat.choose_self,
      Nat.add_sub_cancel_left,Nat.sub_self,pow_zero,pow_one,Nat.cast_one]
    ring
  · intro i hi hne
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [descPochhammer_natDegree]
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne

end Lifting

theorem trace_sum {q t : ℕ} (hq : 0 < q) (r : Fin q → ℕ)
    (hf : charlierPoly (-(t : ℤ)) q = ∏ i, (X - C (r i : ℤ))) :
    ∑ i, r i = q*t + ∑ i ∈ range q, i := by
  cases q with
  | zero => omega
  | succ q =>
    have h := Lifting.trace_coeff q t
    have h' := prod_X_sub_C_coeff_card_pred univ (fun i => (r i : ℤ)) (by simp)
    rw [card_univ,Fintype.card_fin,Nat.add_sub_cancel,← hf] at h'
    rw [h] at h'
    have H : (∑ i, (r i : ℤ)) = ((q+1 : ℕ) : ℤ)*t + ∑ i ∈ range (q+1), (i : ℤ) := by
      linarith
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
    exact H

namespace Lifting

/-- A product divisible by more prime powers than the sum of the
two proposed bounds violates at least one bound. -/
theorem split_power {P x y : ℤ} (hp : Prime P) {e n : ℕ}
    (h : P^(e+n+1) ∣ x*y) : P^(e+1) ∣ x ∨ P^(n+1) ∣ y := by
  induction e generalizing x with
  | zero =>
    by_cases hx : P ∣ x
    · left
      simpa
    · right
      rw [zero_add] at h
      exact hp.pow_dvd_of_dvd_mul_left _ hx h
  | succ e ih =>
    by_cases hx : P ∣ x
    · obtain ⟨x,rfl⟩ := hx
      rw [show e+1+n+1 = e+n+1+1 by omega,pow_succ',mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at h
      rcases ih h with hx|hy
      · left
        rw [pow_succ']
        exact mul_dvd_mul_left _ hx
      · exact Or.inr hy
    · right
      exact (pow_dvd_pow _ (by omega : n+1 ≤ e+1+n+1)).trans
        (hp.pow_dvd_of_dvd_mul_left _ hx h)

theorem one_factor {α : Type*} {P : ℤ} (hp : Prime P) (e : ℕ)
    (f : α → ℤ) (D : α → Prop) [DecidablePred D] (hf : ∀ i, P ∣ f i → D i)
    (s : Finset α) (hd : P^(e * (s.filter D).card + 1) ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, P^(e+1) ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert i s hi ih =>
    rw [prod_insert hi,filter_insert] at hd
    have hnext : P^(e+1) ∣ f i ∨ P^(e*(s.filter D).card+1) ∣ ∏ j ∈ s, f j := by
      by_cases hD : D i
      · rw [ite_eq_left hD, card_insert_of_notMem (fun h => hi (mem_filter.mp h).1),
          Nat.mul_add, Nat.mul_one, Nat.add_comm _ e] at hd
        exact split_power hp hd
      · rw [ite_eq_right hD] at hd
        exact Or.inr (hp.pow_dvd_of_dvd_mul_left _ (mt (hf i) hD) hd)
    rcases hnext with h|h
    · exact ⟨i,mem_insert_self _ _,h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j,mem_insert_of_mem hj,h⟩

theorem roots_linear {F ι : Type*} [Field F] (s : Finset ι) (f : ι → F) :
    (∏ i ∈ s, (X - C (f i))).roots = s.val.map f := by
  simpa only [Multiset.map_map, Function.comp_def] using!
    roots_multiset_prod_X_sub_C (s.val.map f)

theorem count_eq {q p t : ℕ} (hp : p.Prime) (ht : p ∣ t) (r : Fin q → ℕ)
    (hf : charlierPoly (-(t : ℤ)) q = ∏ i, (X - C (r i : ℤ))) (a : ℕ) :
    (univ.filter fun i => (a : ZMod p) = (r i : ZMod p)).card =
    ((range q).filter fun j : ℕ => (a : ZMod p) = (j : ZMod p)).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : charlierPoly (-(t : ZMod p)) q = ∏ i, (X - C (r i : ZMod p)) := by
    simpa only [charlierPoly_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      map_neg, map_natCast, Polynomial.map_natCast] using
        congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hf
  rw [(ZMod.natCast_eq_zero_iff t p).mpr ht, neg_zero, charlierPoly_zero, desc_prod] at h
  have hh := congrArg Polynomial.roots h.symm
  rw [roots_linear,roots_linear] at hh
  have hc := congrArg (Multiset.count (a : ZMod p)) hh
  rw [Multiset.count_map,Multiset.count_map] at hc
  exact hc

theorem size_mod {p q a : ℕ} (hq : q < 2*p) :
    ((range q).filter fun j : ℕ => (a : ZMod p) = (j : ZMod p)).card ≤ 2 ∧
    (a < p → q ≤ a + p →
    ((range q).filter fun j : ℕ => (a : ZMod p) = (j : ZMod p)).card ≤ 1) := by
  let s := (range q).filter fun j : ℕ => (a : ZMod p) = (j : ZMod p)
  have ht {j : ℕ} (hj : j ∈ s) : j = a % p ∨ j = a % p + p := by
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    rw [ZMod.natCast_eq_natCast_iff'] at he
    rw [he]
    have h := mem_range.mp hj
    by_cases h' : j < p
    · exact Or.inl (Nat.mod_eq_of_lt h').symm
    right
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ j), Nat.mod_eq_of_lt (by omega : j-p < p)]
    omega
  constructor
  · have hs : s ⊆ {a % p, a % p + p} := by
      intro j hj
      simpa using ht hj
    exact (card_le_card hs).trans ((card_insert_le (a % p) {a % p + p}).trans (by simp))
  · intro ha hb
    have hs : s ⊆ {a} := by
      intro j hj
      have h := ht hj
      have := mem_range.mp (mem_filter.mp hj).1
      rw [Nat.mod_eq_of_lt ha] at h
      exact mem_singleton.mpr (by omega)
    exact (card_le_card hs).trans (by simp)

/-- At slot a all falling factorials past index a vanish.
The term at index a can supply one more prime factor. -/
theorem eval_power {q p t a e m : ℕ} (ha : a < q)
    (he : 0 < e) (hd : p^e ∣ t)
    (hm : m ≤ q-a) (hex : m = q-a → p ∣ q.choose a * a.factorial) :
    (p : ℤ)^(e*m+1) ∣ (charlierPoly (-(t : ℤ)) q).eval (a : ℤ) := by
  rw [charlierPoly,eval_finsetSum]
  apply Finset.dvd_sum
  intro j _
  rw [eval_C_mul,descPochhammer_eval_eq_descFactorial,mul_assoc]
  by_cases hj : a < j
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]
  have hp : (p : ℤ)^e ∣ -(t : ℤ) := by
    rw [dvd_neg]
    exact_mod_cast hd
  have hpj : (p : ℤ)^(e*(q-j)) ∣ (-(t : ℤ))^(q-j) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hp _
  by_cases h : m < q-j
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.mul_lt_mul_of_pos_left h he)).trans hpj) _
  have hj' : j = a := by omega
  subst j
  have hma : m = q-a := by omega
  have hdiv := hex hma
  rw [hma,pow_succ,Nat.descFactorial_self]
  exact mul_dvd_mul hpj (by exact_mod_cast hdiv)

/-- If m roots reduce to a modulo p, it suffices that P(a) be
divisible by p^(e*m+1). Here m ≤ 2. At a=q−2 with m=2 the extra
factor comes from a!, and at a=q−1 with p=q it comes from q. -/
theorem per_slot {q t p e a : ℕ}
    (h3 : 3 ≤ p) (hp : p.Prime) (hq : q < 2*p)
    (he : 0 < e) (hd : p^e ∣ t) (r : Fin q → ℕ)
    (hf : charlierPoly (-(t : ℤ)) q = ∏ i, (X - C (r i : ℤ)))
    (ha : a < q) (hvalid : a ≠ q-1 ∨ p = q) :
    ∃ i, r i ≡ a [MOD p^(e+1)] := by
  let D : Fin q → Prop := fun i => (a : ZMod p) = (r i : ZMod p)
  let m := (univ.filter D).card
  have hpt : p ∣ t := (dvd_pow_self p he.ne').trans hd
  have hc : m ≤ 2 ∧ (a < p → q ≤ a+p → m ≤ 1) := by
    dsimp only [m,D]
    rw [count_eq hp hpt r hf a]
    exact size_mod hq
  have hm : m ≤ q-a := by
    by_cases hl : a = q-1
    · have := hc.2 (by omega) (by omega)
      omega
    omega
  have hext (h : m = q-a) : p ∣ q.choose a * a.factorial := by
    by_cases hl : p ≤ a
    · exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hl) _
    have := hc.2 (by omega) (by omega)
    have hq' : q = a+1 := by omega
    have hpa : p = a+1 := by omega
    rw [hq',Nat.choose_succ_self_right,← hpa]
    exact dvd_mul_right _ _
  have hprod := eval_power ha he hd hm hext
  rw [hf,eval_prod] at hprod
  simp only [eval_sub,eval_X,eval_C] at hprod
  have hd' (i : Fin q) (h : (p : ℤ) ∣ (a : ℤ) - (r i : ℤ)) : D i :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_iff_dvd.mpr h).symm
  obtain ⟨i,_,hi⟩ := one_factor (Nat.prime_iff_prime_int.mp hp) e
    (fun i => (a : ℤ) - (r i : ℤ)) D hd' univ hprod
  refine ⟨i,Nat.modEq_iff_dvd.mpr ?_⟩
  rw [Nat.cast_pow]
  exact hi

end Lifting

/-- Assign distinct roots to the integer slots modulo one further prime
power. Only the final slot can fail, and it also lifts when p = q. -/
theorem matching {q t p e : ℕ}
    (h3 : 3 ≤ p) (hp : p.Prime) (hq : q < 2*p) (_ht : 0 < t)
    (he : 0 < e) (hd : p^e ∣ t) (r : Fin q → ℕ)
    (hf : charlierPoly (-(t : ℤ)) q = ∏ i, (X - C (r i : ℤ))) :
    ∃ σ : Equiv.Perm (Fin q), ∀ i, ((σ i).val ≠ q-1 ∨ p=q) →
      r i ≡ (σ i).val [MOD p^(e+1)] := by
  let s := univ.filter fun a : Fin q => a.val ≠ q-1 ∨ p=q
  have hchoice (a : Fin q) : ∃ i : Fin q, a ∈ s → r i ≡ a.val [MOD p^(e+1)] := by
    by_cases h : a ∈ s
    · obtain ⟨i,hi⟩ := Lifting.per_slot h3 hp hq he hd r hf a.isLt (mem_filter.mp h).2
      exact ⟨i,fun _ => hi⟩
    exact ⟨a,fun ha => (h ha).elim⟩
  choose f hf' using hchoice
  have hlt : q < p^(e+1) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hp.pos (show 2 ≤ e+1 by omega))
    rw [sq]
    exact hq.trans_le (Nat.mul_le_mul_right p (by omega))
  have hinj : Set.InjOn f (s : Set (Fin q)) := by
    intro a ha b hb heq
    have hh := hf' a ha
    rw [heq] at hh
    exact Fin.ext ((hh.symm.trans (hf' b hb)).eq_of_lt_of_lt
      (a.isLt.trans hlt) (b.isLt.trans hlt))
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (by simp)
    (show s.image f ⊆ univ from subset_univ _) hinj
  let τ : Equiv.Perm (Fin q) := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have hlift (a : Fin q) (ha : a ∈ s) : r (τ a) ≡ a.val [MOD p^(e+1)] := by
    change r (g a).val ≡ a.val [MOD p^(e+1)]
    rw [hg a ha]
    exact hf' a ha
  refine ⟨τ.symm, fun i hi => ?_⟩
  simpa only [Equiv.apply_symm_apply] using
    hlift (τ.symm i) (mem_filter.mpr ⟨mem_univ _, hi⟩)

end PCIntegral

/-!
# Integer roots cannot satisfy the spectral pairing and the prime matching

Subtract the spectral pair sum, centered at 2t, from the corresponding
sum of residue representatives. These differences have sum zero. Except
at the two possible occurrences of the last representative, they all have
the same nonzero residue modulo p^(e+1). Their range is shorter than this
modulus, so they agree as integers. The exceptional terms cannot cancel
the others.
-/

open Finset

namespace PCIntegral

private lemma pairing_sizes {q p : ℕ} (h3 : 3 ≤ p)
    (hsize : p = q ∨ (q = 4 ∧ p = 7) ∨ (6 ≤ q ∧ q = p + 1) ∨
      (9 ≤ q ∧ 7 ≤ p ∧ q < 2 * p)) :
    let L := if q = 6 then 9 else 2 * (q-1)
    3 ≤ q ∧ 2 * L < p ^ 2 ∧ (p = q ∨ 2 * L < (q-2) * p) := by
  intro L
  have hq : 3 ≤ q := by omega
  have hL : 2 * L + 4 ≤ 4 * q := by unfold L; split <;> omega
  refine ⟨hq, ?_⟩
  rcases hsize with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, hp, hp'⟩
  · exact ⟨by nlinarith, Or.inl h⟩
  · subst q p
    norm_num [L]
  · have hp : 5 ≤ p := by omega
    refine ⟨by nlinarith, Or.inr ?_⟩
    by_cases h6 : q = 6
    · have h5 : p = 5 := by omega
      subst q p
      norm_num [L]
    have h7 : 7 ≤ q := by omega
    have hm : 5 ≤ q - 2 := by omega
    nlinarith
  · have hbound : 2 * L + 8 ≤ 8 * p := by omega
    refine ⟨by nlinarith, Or.inr ?_⟩
    exact lt_of_lt_of_le (show 2 * L < (q-2) * 7 by omega) (Nat.mul_le_mul_left _ hp)

private lemma divides_absolute {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with hb | hb
  · rwa [abs_of_nonneg hb]
  · rwa [abs_of_nonpos hb, Int.dvd_neg]

/-- A majority of equal nonzero differences cannot be cancelled by the
few exceptional terms when their total possible magnitude is too small. -/
private lemma imbalance {q p m t L : ℕ} (h3 : 3 ≤ q)
    (hp : 0 < p) (hshort : 2 * L < m)
    (hgap : p = q ∨ 2 * L < (q-2) * p)
    (hpm : p ∣ m) (hpt : p ∣ t) (hnt : ¬m ∣ t)
    (B : Finset (Fin q)) (hb : B.card ≤ 2) (hb0 : p = q → B = ∅)
    (D : Fin q → ℤ) (hs : ∑ i, D i = 0) (hL : ∀ i, |D i| ≤ L)
    (hc : ∀ i ∈ Bᶜ, (t : ℤ) ≡ D i [ZMOD m]) : False := by
  have hcard : Bᶜ.card + B.card = q := by simp
  have hg : q-2 ≤ Bᶜ.card := by omega
  have hbudget : B.card * L < Bᶜ.card * p := by
    rcases hgap with he | hn
    · have hzero : B.card = 0 := by rw [hb0 he, card_empty]
      have hn : 0 < Bᶜ.card := by omega
      rw [hzero, zero_mul]
      exact Nat.mul_pos hn hp
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right L hb)
        (hn.trans_le (Nat.mul_le_mul_right p hg))
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < Bᶜ.card by omega)
  have hci := hc i hi
  have hne : D i ≠ 0 := by
    intro he
    rw [he, Int.modEq_zero_iff_dvd] at hci
    exact hnt (by exact_mod_cast hci)
  have hd : (p : ℤ) ∣ D i := by
    have hp' : (p : ℤ) ∣ m := by exact_mod_cast hpm
    have ht' : (p : ℤ) ∣ t := by exact_mod_cast hpt
    simpa using dvd_add (hp'.trans hci.dvd) ht'
  have hlow : (p : ℤ) ≤ |D i| := Int.le_of_dvd (abs_pos.mpr hne) (divides_absolute hd)
  have heq (j : Fin q) (hj : j ∈ Bᶜ) : D j = D i := by
    by_contra h
    have hd' : (m : ℤ) ∣ D j - D i := (hci.symm.trans (hc j hj)).dvd
    have hl := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) (divides_absolute hd')
    have hu : |D j - D i| ≤ 2 * (L : ℤ) := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith [hL j, hL i]
    exact (not_le_of_gt hshort) (by exact_mod_cast hl.trans hu)
  have hsum : (Bᶜ.card : ℤ) * D i = -∑ j ∈ B, D j := by
    rw [← sum_compl_add_sum B] at hs
    rw [sum_congr rfl heq, sum_const, nsmul_eq_mul] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hle : (Bᶜ.card : ℤ) * p ≤ (B.card : ℤ) * L := by
    calc
      _ ≤ (Bᶜ.card : ℤ) * |D i| := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = |(Bᶜ.card : ℤ) * D i| := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ Bᶜ.card)]
      _ = |∑ j ∈ B, D j| := by rw [hsum, abs_neg]
      _ ≤ ∑ j ∈ B, |D j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ B, (L : ℤ) := sum_le_sum (fun j _ => hL j)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  exact (not_le_of_gt hbudget) (by exact_mod_cast hle)

private lemma pairing_trace {q t : ℕ} (r : Fin q → ℕ)
    (σ τ : Equiv.Perm (Fin q)) (hs : ∑ i, r i = q*t + ∑ i ∈ range q, i) :
    ∑ i : Fin q, (((σ i).val : ℤ) + (σ (τ i)).val -
      ((r i : ℤ) + r (τ i) - 2 * t)) = 0 := by
  have hσ : ∑ i : Fin q, ((σ i).val : ℤ) = ∑ j ∈ range q, (j : ℤ) := by
    rw [Equiv.sum_comp σ (fun j => (j.val : ℤ))]
    exact Fin.sum_univ_eq_sum_range (fun j => (j : ℤ)) q
  have hr : ∑ i : Fin q, (r i : ℤ) = (q : ℤ) * t + ∑ j ∈ range q, (j : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hs
    push_cast at h
    exact h
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [Equiv.sum_comp τ (fun j => ((σ j).val : ℤ)), Equiv.sum_comp τ (fun j => (r j : ℤ)), hσ, hr]
  ring

/-- Only q=6 needs the additional unit of slack provided by pairing
distinct labels. -/
private lemma paired_range {q t : ℕ} (r : Fin q → ℕ) (σ τ : Equiv.Perm (Fin q))
    (hfix : Even q → ∀ i, τ i ≠ i)
    (hl : ∀ i, 2*t ≤ r i + r (τ i)) (hu : ∀ i, r i + r (τ i) ≤ 2*t + 2*(q-1))
    (i : Fin q) :
    |((σ i).val : ℤ) + (σ (τ i)).val - ((r i : ℤ) + r (τ i) - 2 * t)| ≤
      ((if q = 6 then 9 else 2 * (q-1) : ℕ) : ℤ) := by
  have h1 := (σ i).isLt
  have h2 := (σ (τ i)).isLt
  have h3 := hl i
  have h4 := hu i
  rw [abs_le]
  split
  · next hq =>
      have hne : (σ (τ i)).val ≠ (σ i).val := fun h =>
        hfix (by rw [hq]; exact ⟨3, rfl⟩) i (σ.injective (Fin.ext h))
      omega
  · omega

/-- The matching of residue representatives conflicts with the spectral
pairing, using the trace to cancel all differences. -/
theorem pairing_contradiction {q t p e : ℕ} (h3 : 3 ≤ p) (hp : p.Prime)
    (hsize : p = q ∨ (q = 4 ∧ p = 7) ∨ (6 ≤ q ∧ q = p + 1) ∨
      (9 ≤ q ∧ 7 ≤ p ∧ q < 2 * p))
    (he : 0 < e) (hd : p^e ∣ t) (hnd : ¬p^(e+1) ∣ t)
    (r : Fin q → ℕ) (σ τ : Equiv.Perm (Fin q))
    (hm : ∀ i, ((σ i).val ≠ q-1 ∨ p=q) → r i ≡ (σ i).val [MOD p^(e+1)])
    (hfix : Even q → ∀ i, τ i ≠ i)
    (hl : ∀ i, 2*t ≤ r i + r (τ i)) (hu : ∀ i, r i + r (τ i) ≤ 2*t + 2*(q-1))
    (hs : ∑ i, r i = q*t + ∑ i ∈ range q, i) : False := by
  obtain ⟨hq, hshort, hgap⟩ := pairing_sizes h3 hsize
  let L := if q = 6 then 9 else 2 * (q-1)
  let z := σ.symm ⟨q-1, by omega⟩
  let B : Finset (Fin q) := if p = q then ∅ else {z, τ.symm z}
  have hb : B.card ≤ 2 := by
    unfold B
    split
    · simp
    · exact (card_insert_le _ _).trans (by simp)
  have hb0 (h : p = q) : B = ∅ := by simp [B, h]
  have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide : 0 < 2) h)
  have hnt : ¬p^(e+1) ∣ 2*t := fun h => hnd ((hcop.pow_left _).dvd_of_dvd_mul_left h)
  have hpt : p ∣ 2*t := dvd_mul_of_dvd_right ((dvd_pow_self _ he.ne').trans hd) _
  have hshort' : 2 * L < p^(e+1) :=
    hshort.trans_le (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e+1))
  let D (i : Fin q) : ℤ := (σ i).val + ((σ (τ i)).val : ℤ) - ((r i : ℤ) + r (τ i) - 2 * t)
  apply imbalance hq hp.pos hshort' hgap (dvd_pow_self _ (Nat.succ_ne_zero e)) hpt hnt B
    hb hb0 D (pairing_trace r σ τ hs) (paired_range r σ τ hfix hl hu)
  intro i hi
  have hm' (j : Fin q) (hj : p ≠ q → j ≠ z) :
      r j ≡ (σ j).val [MOD p^(e+1)] := by
    apply hm
    by_cases h : p = q
    · exact Or.inr h
    refine Or.inl fun hx => hj h ?_
    apply σ.injective
    rw [show σ z = ⟨q-1, by omega⟩ from σ.apply_symm_apply _]
    exact Fin.ext hx
  have hbad (h : p ≠ q) : i ≠ z ∧ τ i ≠ z := by
    have h' := mem_compl.mp hi
    simp [B, h] at h'
    exact ⟨h'.1, fun heq => h'.2 (τ.eq_symm_apply.mpr heq)⟩
  have hpair := (hm' i fun h => (hbad h).1).add (hm' (τ i) fun h => (hbad h).2)
  have hdiv := (Int.natCast_modEq_iff.mpr hpair).dvd
  apply Int.modEq_iff_dvd.mpr
  convert hdiv using 1
  dsimp [D]
  ring

end PCIntegral

namespace PCIntegral

open Polynomial

/-- Four stages of the three-term recurrence over the field of seven elements. -/
private def value_four (s x : ZMod 7) : ZMod 7 :=
  let a := x - s
  let b := (a - 1) * a - s
  let c := (a - 2) * b - 2*s*a
  (a - 3) * c - 3*s*b

private lemma value_four_eval (s x : ZMod 7) :
    (charlierPoly (-s) 4).eval x = value_four s x := by
  have h0 : charlierPoly (-s) 0 = 1 := by simp [charlierPoly]
  have h1 : charlierPoly (-s) 1 = X + C (-s) := by
    rw [charlierPoly_succ (-s) 0]
    simp [h0]
  rw [charlierPoly_recurrence 2, charlierPoly_recurrence 1, charlierPoly_recurrence 0, h0, h1]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_natCast, eval_one]
  unfold value_four
  push_cast
  ring

private def check_seven (P : ZMod 7 → Prop) [DecidablePred P] (f : ZMod 7 → Bool) : Bool :=
  ([0,1,2,3,4,5,6] : List (ZMod 7)).all fun x => if P x then f x else true

private lemma check_seven_iff (P : ZMod 7 → Prop) [DecidablePred P] (f : ZMod 7 → Bool) :
    check_seven P f = true ↔ ∀ x, P x → f x = true := by
  have h : ∀ x : ZMod 7, x ∈ ([0,1,2,3,4,5,6] : List (ZMod 7)) := by decide
  rw [check_seven, List.all_eq_true]
  simp only [h, forall_true_left]
  exact forall_congr' fun x => by split <;> simp_all

/-- For nonzero s, four roots (allowing repetitions) never reproduce the
value of the monic quartic at 4. Each root test restricts the next branch. -/
private lemma four_obstruction :
    ∀ s : ZMod 7, s ≠ 0 →
    ∀ a : ZMod 7, value_four s a = 0 →
    ∀ b : ZMod 7, value_four s b = 0 →
    ∀ c : ZMod 7, value_four s c = 0 →
    ∀ d : ZMod 7, value_four s d = 0 →
    value_four s 4 ≠ (4-a)*(4-b)*(4-c)*(4-d) := by
  have h : check_seven (· ≠ 0) (fun s =>
      check_seven (fun a => value_four s a = 0) (fun a =>
      check_seven (fun b => value_four s b = 0) (fun b =>
      check_seven (fun c => value_four s c = 0) (fun c =>
      check_seven (fun d => value_four s d = 0) (fun d =>
        decide (value_four s 4 ≠ (4-a)*(4-b)*(4-c)*(4-d))))))) = true := by decide
  simpa only [check_seven_iff, decide_eq_true_iff] using h

theorem seven_dvd_four {t : ℕ} (r : Fin 4 → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier 4 (r i) (t : ℝ) = 0) : 7 ∣ t := by
  have hf := charlier_factor r hr hz (ZMod 7)
  have fact (x : ZMod 7) : value_four t x = ∏ i, (x - r i) := by
    rw [← value_four_eval, hf, eval_prod]
    simp
  have hroot (i : Fin 4) : value_four t (r i) = 0 := by
    rw [fact]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  by_contra ht
  exact four_obstruction t ht _ (hroot 0) _ (hroot 1) _ (hroot 2) _ (hroot 3)
    ((fact 4).trans (Fin.prod_univ_four _))

/-- A prime strictly above q/2 with enough room in the size estimates.
Only q = 4 uses a prime exceeding q. -/
private lemma matching_prime {q : ℕ} (hq : 3 ≤ q) :
    ∃ p : ℕ, 3 ≤ p ∧ p.Prime ∧ q < 2*p ∧ (p ≤ q ∨ (q = 4 ∧ p = 7)) ∧
      (p = q ∨ (q = 4 ∧ p = 7) ∨ (6 ≤ q ∧ q = p + 1) ∨
        (9 ≤ q ∧ 7 ≤ p ∧ q < 2 * p)) := by
  rcases le_or_gt 12 q with h | h
  · obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (q / 2) (by omega)
    exact ⟨p, by omega, hp, by omega, Or.inl (by omega), by omega⟩
  interval_cases q
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩

/-- Integral splitting in degree at least three contradicts the elementary
spectral pairing and the congruences at primes up to the degree. -/
theorem high_degree_arithmetic {q t : ℕ} (hq : 3 ≤ q) (ht : 0 < t)
    (r : Fin q → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier q (r i) (t : ℝ) = 0)
    (hpdiv : ∀ p : ℕ, p.Prime → p ≤ q → p ∣ t)
    (hpair : ∃ τ : Equiv.Perm (Fin q), (Even q → ∀ i, τ i ≠ i) ∧
      (∀ i, 2*t ≤ r i + r (τ i)) ∧ (∀ i, r i + r (τ i) ≤ 2*t + 2*(q-1))) : False := by
  obtain ⟨p, h3, hp, hbound, hcases, hsize⟩ := matching_prime hq
  have hpt : p ∣ t := by
    rcases hcases with hpq | ⟨h4,h7⟩
    · exact hpdiv p hp hpq
    · subst p q
      exact seven_dvd_four r hr hz
  let e := t.factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd ht.ne' hpt
  have hd : p^e ∣ t := (hp.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl
  have hnd : ¬p^(e+1) ∣ t := Nat.pow_succ_factorization_not_dvd ht.ne' hp
  have hf := charlier_factor r hr hz ℤ
  obtain ⟨σ, hm⟩ := matching h3 hp hbound ht he hd r hf
  obtain ⟨τ, hfix, hl, hu⟩ := hpair
  exact pairing_contradiction h3 hp hsize he hd hnd r σ τ hm hfix hl hu
    (trace_sum (by omega) r hf)

end PCIntegral

namespace PCIntegral
open Polynomial Finset

namespace Lifting

theorem trace_coeff_real (n : ℕ) (t : ℝ) :
    (charlierPoly (-t) (n+1)).coeff n =
      - ((n+1 : ℕ) : ℝ) * t - ∑ i ∈ range (n+1), (i : ℝ) := by
  have hd := prod_X_sub_C_coeff_card_pred (range (n+1)) (fun i => (i : ℝ)) (by simp)
  rw [card_range,Nat.add_sub_cancel,← desc_prod] at hd
  have hlead : (descPochhammer ℝ n).coeff n = 1 := by
    simpa using (monic_descPochhammer ℝ n).coeff_natDegree
  rw [charlierPoly,finsetSum_coeff,sum_range_succ,
    sum_eq_single_of_mem n (mem_range.mpr n.lt_succ_self)]
  · simp only [coeff_C_mul,hd,hlead,Nat.choose_succ_self_right,Nat.choose_self,
      Nat.add_sub_cancel_left,Nat.sub_self,pow_zero,pow_one,Nat.cast_one]
    ring
  · intro i hi hne
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [descPochhammer_natDegree]
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne

end Lifting

theorem trace_real {q : ℕ} {t : ℝ} (hq : 0 < q) (r : Fin q → ℤ)
    (hf : charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ))) :
    ∑ i, (r i : ℝ) = q*t + ∑ i ∈ range q, (i : ℝ) := by
  cases q with
  | zero => omega
  | succ q =>
    have h := Lifting.trace_coeff_real q t
    have h' := prod_X_sub_C_coeff_card_pred univ (fun i => (r i : ℝ)) (by simp)
    rw [card_univ,Fintype.card_fin,Nat.add_sub_cancel,← hf] at h'
    rw [h] at h'
    linarith

theorem trace_nat {q : ℕ} {t : ℝ} (hq : 0 < q) (ht : 0 < t) (r : Fin q → ℕ)
    (hf : charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ))) :
    ∃ m : ℕ, 0 < m ∧ t = (m : ℝ) / q := by
  have H := trace_real (t := t) hq (fun i => (r i : ℤ)) (by simpa using hf)
  let u := ∑ i, r i
  let v := ∑ i ∈ range q, i
  have h : (u : ℝ) = q*t + v := by
    dsimp only [u,v]
    rw [Nat.cast_sum,Nat.cast_sum]
    simpa only [Int.cast_natCast] using H
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hv : (v : ℝ) < u := by linarith [mul_pos hq' ht]
  have hu : v < u := by exact_mod_cast hv
  refine ⟨u-v,Nat.sub_pos_of_lt hu,(eq_div_iff hq'.ne').mpr ?_⟩
  rw [Nat.cast_sub hu.le]
  linarith

end PCIntegral

namespace PCIntegral

open Polynomial Finset

/-- All integral roots would be strictly negative. Their absolute values have
geometric mean -t, while the trace makes their arithmetic mean smaller. -/
theorem charlier_negative {q : ℕ} {t : ℝ} (hq : 2 ≤ q) (ht : t < 0) (r : Fin q → ℤ)
    (hf : charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ))) : False := by
  have hq0 : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have ha : 0 < -t := neg_pos.mpr ht
  have hpos (k : ℕ) : 0 < charlier q k t := by
    unfold charlier
    refine sum_pos' (fun i _ => by positivity) ⟨0, mem_range.mpr (Nat.succ_pos _), ?_⟩
    simpa using pow_pos ha q
  have hn (i : Fin q) : 0 < -(r i : ℝ) := by
    have h : r i < 0 := by
      by_contra! he
      have hi : ((r i).toNat : ℝ) = (r i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg he
      have h0 := hpos (r i).toNat
      rw [← charlierPoly_eval, hi, hf, eval_prod, prod_eq_zero (mem_univ i) (by simp)] at h0
      exact lt_irrefl _ h0
    exact neg_pos.mpr (by exact_mod_cast h)
  have hp := congrArg (fun f : ℝ[X] => f.eval 0) hf
  simp only [charlierPoly_eval_zero, eval_prod, eval_sub, eval_X, eval_C, zero_sub] at hp
  have hm := Real.geom_mean_le_arith_mean univ (fun _ : Fin q => (1:ℝ))
    (fun i => -(r i : ℝ)) (fun _ _ => zero_le_one) (by simpa using hqR)
    (fun i _ => (hn i).le)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hm
  rw [← hp, Real.pow_rpow_inv_natCast ha.le hq0.ne', le_div_iff₀ hqR] at hm
  have hs := trace_real hq0 r hf
  have hi : 0 < ∑ i ∈ range q, (i : ℝ) :=
    sum_pos' (fun i _ => Nat.cast_nonneg _) ⟨1, mem_range.mpr hq, by simp⟩
  rw [sum_neg_distrib] at hm
  linarith

end PCIntegral

namespace PCJacobi
open PCIntegral
open scoped InnerProductSpace

def edge (t : ℝ) (i : ℕ) := Real.sqrt ((i : ℝ) * t)

def D (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal fun i => (i.val : ℝ)

def J (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal fun i => (-1 : ℝ) ^ i.val

def A (q : ℕ) (t : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (i.val : ℝ) else 0) +
    (if j.val + 1 = i.val then edge t i.val else 0) +
    (if i.val + 1 = j.val then edge t j.val else 0)

theorem symmetric (q : ℕ) (t : ℝ) : (A q t).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  by_cases h : i = j
  · rw [h]
  · simp only [A, Matrix.of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), zero_add]
    rw [add_comm]

private theorem sign_sq (i : ℕ) : (-1 : ℝ)^i * (-1)^i = 1 := by
  rw [← mul_pow]
  norm_num

theorem invol (q : ℕ) : J q * J q = 1 := by
  simp [J, Matrix.diagonal_mul_diagonal, sign_sq]

theorem conjugate (q : ℕ) (t : ℝ) :
    J q * A q t * J q = (2 : ℝ) • D q - A q t := by
  ext i j
  rw [J, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mul_right_comm, D, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    rw [sign_sq]
    simp [A]
    ring
  rw [ite_eq_right h]
  by_cases he : j.val + 1 = i.val ∨ i.val + 1 = j.val
  · have hp : (-1 : ℝ) ^ i.val * (-1) ^ j.val = -1 := by
      rcases he with he | he
      · rw [← he, pow_succ, mul_right_comm, sign_sq, one_mul]
      · rw [← he, pow_succ, ← mul_assoc, sign_sq, one_mul]
    simp [hp]
  · push Not at he
    simp [A, h, he.1, he.2]

theorem A_symm (q : ℕ) (t : ℝ) : (A q t).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetric q t)

theorem conjugate_symm (q : ℕ) (t : ℝ) :
    ((2 : ℝ) • D q - A q t).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  rw [← conjugate]
  have hj : (J q).IsHermitian := Matrix.isHermitian_diagonal _
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hj.eq, (symmetric q t).eq, mul_assoc]

theorem D_bound {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    0 ≤ ⟪v, (D q).toEuclideanLin v⟫_ℝ ∧
    ⟪v, (D q).toEuclideanLin v⟫_ℝ ≤ ((q : ℝ) - 1) * ⟪v,v⟫_ℝ := by
  have hD : ⟪v, (D q).toEuclideanLin v⟫_ℝ = ∑ i : Fin q, (i.val : ℝ) * (v i)^2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct,
      D, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial, mul_assoc, sq]
  have hv : ⟪v,v⟫_ℝ = ∑ i : Fin q, (v i)^2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial, sq]
  rw [hD, hv, Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_sub_iff_add_le]
    exact_mod_cast i.isLt

private theorem row_lower {q : ℕ} (t : ℝ) (w : ℕ → ℝ) (i : Fin q) :
    (∑ j : Fin q, (if j.val + 1 = i.val then edge t i.val else 0) * w j.val) =
      edge t i.val * w (i.val - 1) := by
  by_cases h : i.val = 0
  · simp [edge, h]
  let j : Fin q := ⟨i.val-1, by omega⟩
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left (show j.val + 1 = i.val by dsimp [j]; omega)]
  · intro a _ e
    have he : a.val + 1 ≠ i.val := fun ha => e (Fin.ext (by dsimp [j]; omega))
    rw [ite_eq_right he, zero_mul]
  · simp

private theorem row_upper {q : ℕ} (t : ℝ) (w : ℕ → ℝ) (i : Fin q) (hw : w q = 0) :
    (∑ j : Fin q, (if i.val + 1 = j.val then edge t j.val else 0) * w j.val) =
      edge t (i.val + 1) * w (i.val + 1) := by
  by_cases h : i.val + 1 < q
  · let j : Fin q := ⟨i.val + 1, h⟩
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (show i.val + 1 = j.val from rfl)]
    · intro a _ e
      have he : i.val + 1 ≠ a.val := fun ha => e (Fin.ext ha.symm)
      rw [ite_eq_right he, zero_mul]
    · simp
  · rw [show i.val + 1 = q by omega, hw, mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right (Ne.symm a.isLt.ne), zero_mul]

theorem A_apply {q : ℕ} (t : ℝ) (w : ℕ → ℝ) (hw : w q = 0) (i : Fin q) :
    ((A q t).toEuclideanLin (WithLp.toLp 2 (fun j : Fin q => w j.val))) i =
      (i.val : ℝ) * w i.val + edge t i.val * w (i.val - 1) +
      edge t (i.val + 1) * w (i.val + 1) := by
  change (∑ j : Fin q, A q t i j * w j.val) = _
  simp only [A, Matrix.of_apply, add_mul, Finset.sum_add_distrib, row_lower,
    row_upper t w i hw]
  simp [ite_mul]

/-- Product of the first n positive off-diagonal weights. -/
def normal (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => edge t (n+1) * normal t n

theorem normal_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    normal t n = Real.sqrt ((n.factorial : ℝ) * t^n) := by
  induction n with
  | zero => simp [normal]
  | succ n ih =>
    rw [normal, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ, edge,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    ring

def entry (k : ℕ) (t : ℝ) (i : ℕ) := charlier i k t / normal t i

def vector (q k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i : Fin q => entry k t i.val)

private theorem edge_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < edge t (n+1) := by
  unfold edge
  positivity

private theorem raise_entry {t : ℝ} (ht : 0 < t) (n k : ℕ) :
    edge t (n+1) * entry k t (n+1) = charlier (n+1) k t / normal t n := by
  unfold entry
  rw [normal, ← mul_div_assoc, mul_div_mul_left _ _ (edge_pos ht n).ne']

private theorem lower_entry {t : ℝ} (ht : 0 < t) (n k : ℕ) :
    edge t (n+1) * entry k t n =
    ((n+1:ℕ):ℝ) * t * charlier n k t / normal t (n+1) := by
  have he : edge t (n+1) ^ 2 = ((n+1:ℕ):ℝ) * t := Real.sq_sqrt (by positivity)
  unfold entry
  rw [normal, ← he, sq, mul_assoc, mul_div_mul_left _ _ (edge_pos ht n).ne', mul_div_assoc]

theorem recurrence {t : ℝ} (ht : 0 < t) (k i : ℕ) :
    (i : ℝ) * entry k t i + edge t i * entry k t (i-1) +
      edge t (i+1) * entry k t (i+1) = ((k : ℝ) - t) * entry k t i := by
  rw [raise_entry ht]
  cases i with
  | zero =>
    simp [edge, entry, normal, charlier, Finset.sum_range_succ]
    ring
  | succ n =>
    rw [Nat.succ_sub_one, lower_entry ht, charlier_recurrence]
    unfold entry
    ring

theorem vector_eigen {q k : ℕ} {t : ℝ} (ht : 0 < t) (hroot : charlier q k t = 0) :
    vector q k t ≠ 0 ∧ (A q t).toEuclideanLin (vector q k t) =
      ((k : ℝ)-t) • vector q k t := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp [charlier] at hroot)
  constructor
  · intro hz
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v ⟨0,hq⟩) hz
    simp [vector, entry, normal, charlier] at h
  · ext i
    have hw : entry k t q = 0 := by simp [entry, hroot]
    exact (A_apply t _ hw i).trans (recurrence ht k i.val)

theorem eigen {q k : ℕ} {t : ℝ} (ht : 0 < t) (hroot : charlier q k t = 0) :
    ∃ v : EuclideanSpace ℝ (Fin q), v ≠ 0 ∧
      (A q t).toEuclideanLin v = ((k : ℝ)-t) • v :=
  ⟨_, vector_eigen ht hroot⟩

theorem eigen_conjugate {q k : ℕ} {t : ℝ} (ht : 0 < t) (hroot : charlier q k t = 0) :
    ∃ v : EuclideanSpace ℝ (Fin q), v ≠ 0 ∧
      ((2 : ℝ) • D q - A q t).toEuclideanLin v = ((k : ℝ)-t) • v := by
  obtain ⟨v, hv, hev⟩ := eigen ht hroot
  have hj : (J q).toEuclideanLin ((J q).toEuclideanLin v) = v := by
    have h := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ => M.toEuclideanLin v) (invol q)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toLpLin_one, LinearMap.id_apply] using h
  refine ⟨(J q).toEuclideanLin v, ?_, ?_⟩
  · intro he
    apply hv
    rw [← hj, he, map_zero]
  · rw [← conjugate]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hj, hev, map_smul]

end PCJacobi


open scoped InnerProductSpace
open Finset

namespace PCPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The upper spectral bound for a family of distinct eigenvalues extends
to the entire subspace spanned by their eigenvectors. -/
theorem upperSpace {ι : Type*} [Fintype ι] {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    {μ : ι → ℝ} (hμ : Function.Injective μ)
    (he : ∀ i, ∃ v : E, v ≠ 0 ∧ A v = μ i • v)
    (a : ℝ) (ha : ∀ i, μ i ≤ a) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = Fintype.card ι ∧
      ∀ x ∈ V, ⟪x, A x⟫_ℝ ≤ a * ⟪x,x⟫_ℝ := by
  classical
  choose v hv hAv using he
  have ho : Pairwise fun i j => ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    have h := hA (v i) (v j)
    rw [hAv, hAv, real_inner_smul_left, real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show (μ i - μ j) * ⟪v i, v j⟫_ℝ = 0 by
      rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr (hμ.ne hij))
  refine ⟨Submodule.span ℝ (Set.range v),
    finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hv ho), ?_⟩
  intro x hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [map_sum, inner_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, hAv, smul_comm (c i), real_inner_smul_right]
  apply mul_le_mul_of_nonneg_right (ha i)
  rw [sum_inner, Finset.sum_eq_single i]
  · exact real_inner_self_nonneg
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, ho hji, mul_zero, mul_zero]
  · simp

variable [FiniteDimensional ℝ E]

/-- Two upper spectral spaces of sufficiently large total dimension intersect.
Testing the quadratic form on that intersection gives the paired bound. -/
theorem overlap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (he : ∀ i, ∃ v : E, v ≠ 0 ∧ A v = μ i • v)
    (hf : ∀ j, ∃ v : E, v ≠ 0 ∧ B v = ν j • v)
    {a b d : ℝ} (ha : ∀ i, μ i ≤ a) (hb : ∀ j, ν j ≤ b)
    (hd : ∀ x : E, d * ⟪x,x⟫_ℝ ≤ ⟪x,A x⟫_ℝ + ⟪x,B x⟫_ℝ)
    (hc : Module.finrank ℝ E < Fintype.card ι + Fintype.card κ) : d ≤ a+b := by
  obtain ⟨V, hV, hv⟩ := upperSpace hA hμ he a ha
  obtain ⟨W, hW, hw⟩ := upperSpace hB hν hf b hb
  have hne : V ⊓ W ≠ ⊥ := by
    intro h
    have H := V.finrank_sup_add_finrank_inf_eq W
    rw [h, finrank_bot, hV, hW] at H
    have := Submodule.finrank_le (V ⊔ W)
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply le_of_mul_le_mul_right _ (real_inner_self_pos.mpr hx0)
  rw [add_mul]
  exact (hd x).trans (add_le_add (hv x hx.1) (hw x hx.2))

theorem paired_lower {q : ℕ} (hq : Module.finrank ℝ E = q)
    {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {μ : Fin q → ℝ} (hμ : StrictMono μ)
    (he : ∀ i, ∃ v : E, v ≠ 0 ∧ A v = μ i • v)
    (hf : ∀ j, ∃ v : E, v ≠ 0 ∧ B v = μ j • v)
    {d : ℝ} (hd : ∀ x : E, d * ⟪x,x⟫_ℝ ≤ ⟪x,A x⟫_ℝ + ⟪x,B x⟫_ℝ)
    (i : Fin q) : d ≤ μ i + μ i.rev := by
  apply overlap hA hB
    (μ := fun j : ↥(Iic i) => μ j.val) (ν := fun j : ↥(Iic i.rev) => μ j.val)
    (hμ.injective.comp Subtype.val_injective) (hμ.injective.comp Subtype.val_injective)
    (fun j => he j.val) (fun j => hf j.val)
    (fun j => hμ.monotone (mem_Iic.mp j.prop))
    (fun j => hμ.monotone (mem_Iic.mp j.prop)) hd
  rw [hq, Fintype.card_coe, Fintype.card_coe, Fin.card_Iic, Fin.card_Iic, Fin.val_rev]
  omega

/-- The ordered spectrum of two isospectral maps is paired from opposite ends.
No simultaneous diagonalisation is required. -/
theorem paired {q : ℕ} (hq : Module.finrank ℝ E = q)
    {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {μ : Fin q → ℝ} (hμ : StrictMono μ)
    (he : ∀ i, ∃ v : E, v ≠ 0 ∧ A v = μ i • v)
    (hf : ∀ j, ∃ v : E, v ≠ 0 ∧ B v = μ j • v)
    {d u : ℝ} (hb : ∀ x : E, d * ⟪x,x⟫_ℝ ≤ ⟪x,A x⟫_ℝ + ⟪x,B x⟫_ℝ ∧
      ⟪x,A x⟫_ℝ + ⟪x,B x⟫_ℝ ≤ u * ⟪x,x⟫_ℝ)
    (i : Fin q) : d ≤ μ i + μ i.rev ∧ μ i + μ i.rev ≤ u := by
  refine ⟨paired_lower hq hA hB hμ he hf (fun x => (hb x).1) i, ?_⟩
  have hm : StrictMono fun j : Fin q => -μ j.rev := by
    intro j k hjk
    apply neg_lt_neg
    apply hμ
    simp only [Fin.lt_def, Fin.val_rev] at hjk ⊢
    omega
  have negvec (C : E →ₗ[ℝ] E) (hc : ∀ j, ∃ v : E, v ≠ 0 ∧ C v = μ j • v)
      (j : Fin q) : ∃ v : E, v ≠ 0 ∧ (-C) v = -μ j.rev • v := by
    obtain ⟨v, hv, hv'⟩ := hc j.rev
    exact ⟨v, hv, by rw [LinearMap.neg_apply, hv', neg_smul]⟩
  have hneg : ∀ x : E, -u * ⟪x,x⟫_ℝ ≤ ⟪x,(-A) x⟫_ℝ + ⟪x,(-B) x⟫_ℝ := by
    intro x
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_right, inner_neg_right,
      neg_mul, ← neg_add, neg_le_neg_iff]
    exact (hb x).2
  have nA : (-A).IsSymmetric := by
    intro x y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA x y]
  have nB : (-B).IsSymmetric := by
    intro x y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hB x y]
  have H := paired_lower hq nA nB hm (negvec A he) (negvec B hf) hneg i.rev
  rw [Fin.rev_rev, ← neg_add, neg_le_neg_iff] at H
  exact H

end PCPair

namespace PCJacobi
open PCIntegral

theorem eigen_pairs {q t : ℕ} (ht : 0 < t) (r : Fin q → ℕ)
    (hr : Function.Injective r) (hz : ∀ i, charlier q (r i) (t:ℝ) = 0) :
    ∃ τ : Equiv.Perm (Fin q), (Even q → ∀ i, τ i ≠ i) ∧
      (∀ i, 2*t ≤ r i + r (τ i)) ∧
      (∀ i, r i + r (τ i) ≤ 2*t + 2*(q-1)) := by
  let σ := Tuple.sort r
  let μ := fun i => (r (σ i) : ℝ) - t
  have hm : StrictMono μ := by
    intro i j hij
    apply sub_lt_sub_right
    have hl : r (σ i) ≤ r (σ j) := Tuple.monotone_sort r hij.le
    exact_mod_cast lt_of_le_of_ne hl ((hr.comp σ.injective).ne hij.ne)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hb (i : Fin q) : 0 ≤ μ i + μ i.rev ∧ μ i + μ i.rev ≤ 2 * ((q:ℝ)-1) := by
    refine PCPair.paired finrank_euclideanSpace_fin (A_symm q t)
      (conjugate_symm q t) hm (fun j => eigen ht' (hz (σ j)))
      (fun j => eigen_conjugate ht' (hz (σ j))) ?_ i
    intro v
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      real_inner_smul_right]
    have hd := D_bound v
    constructor <;> linarith only [hd.1, hd.2]
  refine ⟨(σ.symm.trans Fin.revPerm).trans σ, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩ i h
    have hrev : (σ.symm i).rev = σ.symm i := σ.injective (h.trans (σ.apply_symm_apply i).symm)
    have hv := congrArg Fin.val hrev
    rw [Fin.val_rev] at hv
    omega
  · intro i
    have h := (hb (σ.symm i)).1
    dsimp [μ] at h
    rw [σ.apply_symm_apply] at h
    change 2*t ≤ r i + r (σ (σ.symm i).rev)
    exact_mod_cast (show 2*(t:ℝ) ≤ r i + (r (σ (σ.symm i).rev) : ℝ) by linarith)
  · intro i
    have h := (hb (σ.symm i)).2
    dsimp [μ] at h
    rw [σ.apply_symm_apply] at h
    change r i + r (σ (σ.symm i).rev) ≤ 2*t + 2*(q-1)
    have hq : 1 ≤ q := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
    have h' : (r i:ℝ) + r (σ (σ.symm i).rev) ≤ 2*t + 2*((q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub hq, Nat.cast_one]
      linarith
    exact_mod_cast h'

end PCJacobi

namespace PCIntegral

open Polynomial Finset

/-- Uniform obstruction for the positive Poisson regime. -/
theorem obstruction (q m : ℕ) (hq : 3 ≤ q) (hm : 0 < m)
    (r : Fin q → ℕ) (hr : Function.Injective r)
    (hz : ∀ i, charlier q (r i) ((m:ℝ)/q) = 0) : False := by
  obtain ⟨t, ht, htq, hp⟩ := integral_prime hq hm r hr hz
  have hq' : 0 < q := by omega
  have hrt : ∀ i, charlier q (r i) (t:ℝ) = 0 := by
    simpa only [htq, Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity : (q : ℝ) ≠ 0)]
      using hz
  exact high_degree_arithmetic hq ht r hr hrt hp (PCJacobi.eigen_pairs ht r hr hrt)

theorem no_positive_split {q : ℕ} {t : ℝ} (hq : 3 ≤ q) (ht : 0 < t)
    (z : Fin q → ℤ) (hz : charlierPoly (-t) q = ∏ i, (X - C (z i : ℝ))) : False := by
  have hp (i : Fin q) : 0 < z i := by
    have hi : (charlierPoly (-t) q).eval (z i : ℝ) = 0 := by
      rw [hz, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    exact_mod_cast charlier_root_pos q ht hi
  let r (i : Fin q) := (z i).toNat
  have he (i : Fin q) : (r i : ℝ) = z i := by
    exact_mod_cast Int.toNat_of_nonneg (hp i).le
  have hf : charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ)) := by simp only [he, hz]
  obtain ⟨m, hm, hm'⟩ := trace_nat (by omega) ht r hf
  apply obstruction q m hq hm r (charlier_injective ht r hf)
  intro i
  rw [← hm', ← charlierPoly_eval, hf, eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

/-- Classification including the zero parameter and the real extension
outside the orthogonality range. Factors are counted with multiplicity. -/
theorem all_cases (q : ℕ) (t : ℝ) (hq : 0 < q) :
    (∃ r : Fin q → ℤ, charlierPoly (-t) q = ∏ i, (X - C (r i : ℝ))) ↔
      t = 0 ∨ (q = 1 ∧ ∃ z : ℤ, t = z) ∨
        (q = 2 ∧ ∃ m : ℕ, 0 < m ∧ t = (m:ℝ)*(m+1)) := by
  constructor
  · intro h
    by_cases h1 : q = 1
    · subst q
      exact Or.inr (Or.inl ⟨rfl, (charlier_split_one _).mp h⟩)
    rcases lt_trichotomy t 0 with hn | hz | hp
    · exact (charlier_negative (by omega) hn _ h.choose_spec).elim
    · exact Or.inl hz
    · by_cases h2 : q = 2
      · subst q
        exact Or.inr (Or.inr ⟨rfl, (charlier_split_two hp).mp h⟩)
      exact (no_positive_split (by omega) hp _ h.choose_spec).elim
  · rintro (rfl | ⟨rfl, h⟩ | ⟨rfl, m, hm, rfl⟩)
    · exact charlier_split_zero q
    · exact (charlier_split_one _).mpr h
    · exact (charlier_split_two (by positivity)).mpr ⟨m, hm, rfl⟩

end PCIntegral

end

theorem Conjectures.PaperProblems.PoissonCharlierIntegralZeros :
  (by
  classical
  exact ∀ (q : ℕ) (t : ℝ), 0 < q →
    ((∃ r : Fin q → ℤ,
      (∑ j ∈ Finset.range (q+1),
        Polynomial.C ((-t)^(q-j) * (q.choose j : ℝ)) * descPochhammer ℝ j) =
      ∏ i, (Polynomial.X - Polynomial.C (r i : ℝ))) ↔
     t = 0 ∨ (q = 1 ∧ ∃ z : ℤ, t = z) ∨
       (q = 2 ∧ ∃ m : ℕ, 0 < m ∧ t = (m : ℝ) * (m+1)))) := by
  exact PCIntegral.all_cases
